#!/usr/bin/env python3
"""
Rebtel Manager — signed-API edition (scrape + offers + headless buy)
====================================================================
Engine:  Python 3.9+ / requests (stdlib + requests only; Termux-safe)
Purpose: Log into YOUR OWN Rebtel account and VIEW it (profile, balance,
         statistics, payment methods, activity), BROWSE offers, and BUY —
         card tokenized headless via Braintree, with a typed BUY confirm.

MODES
  * Single account on a terminal  -> interactive MANAGER menu:
        1) account snapshot  2) browse offers  3) preview (dry-run)  4) buy  0) quit
  * --bulk FILE  (or piped / non-TTY)  -> scrape-and-save batch, as before.

CHECKOUT CHAIN (confirmed from capture): calculate -> paymentconfiguration ->
  Braintree TokenizeCreditCard (nonce) -> POST orderapi/v4/order/. 3-D Secure /
  device sessionData are the only live-fire unknowns on a real card charge.

HOW REBTEL AUTH ACTUALLY WORKS  (reverse-engineered from app.js)
----------------------------------------------------------------
  * mp.rebtel.com/identity/*  is mParticle ANALYTICS, not account auth.
  * The real account API lives on a cluster of signed hosts:
        userapi / proxyapi / orderapi / salesapi / baseapi . rebtel.com
  * After you log in on the website, the SPA stores a cookie named
        SinchAuthSession   (on .rebtel.com)
    whose URL-encoded JSON value is:
        {"sessionId":"<uuid>","sessionSecret":"<base64>","endpointPath":"..."}
  * Every API call is HMAC-SIGNED. For each request the client builds:
        stringToSign =
            METHOD            + "\\n" +
            base64(MD5(body)) + "\\n" +     # "" when there is no body
            Content-Type      + "\\n" +
            "x-timestamp:" + X-Timestamp + "\\n" +
            path                            # URL pathname only, no host/query
        signature = base64( HMAC_SHA256( base64decode(sessionSecret),
                                         stringToSign ) )
        Authorization = "instance " + sessionId + ":" + signature
  * X-Timestamp must track server time, so the client first calls
        GET baseapi.rebtel.com/v1/timestamp
    (auth: "application <static-uuid>") and applies the offset.

WHAT YOU PROVIDE
  The SinchAuthSession cookie value (the whole {...} blob), OR the
  sessionId + sessionSecret separately. Grab it once from your logged-in
  browser:  DevTools → Application → Cookies → my.rebtel.com →
            SinchAuthSession  (copy the Value).

REQUIREMENTS
  pip install requests

RUN
  python rebtel_manager.py                       # interactive: pick single, then MANAGER menu
  python rebtel_manager.py --number +27XXXXXXXXX --pin 1234
  python rebtel_manager.py --bulk accounts.txt   # scrape many at once (no manager menu)
  python rebtel_manager.py --session '<SinchAuthSession value>'
  REBTEL_NUMBER=+27... REBTEL_PIN=1234 python rebtel_manager.py

BULK FILE  (one account per line; # comments and blanks ignored)
  +27747690943,2000
  +27111111111:5678
  session=<SinchAuthSession value>

CONFIG FILE  (~/.rebtel/config.json)
  { "number": "+27...", "pin": "1234", "output_dir": "./data" }
  { "session": "<SinchAuthSession value>" }
"""

from __future__ import annotations

import argparse
import base64
import getpass
import hashlib
import hmac
import json
import logging
import os
import random
import re
import sys
import time
import urllib.parse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field, asdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any
from uuid import uuid4

try:
    import requests
    from requests.adapters import HTTPAdapter
except ImportError:
    sys.stderr.write("[!] 'requests' not installed.  Termux: pip install requests\n")
    sys.exit(1)


# ===========================================================================
# Constants (all reverse-engineered from the Rebtel web bundle)
# ===========================================================================

# static "application" token (baked into the web bundle) used pre-session:
# clock read, phone normalize, and the PIN authentication call.
BASEAPI = "https://baseapi.rebtel.com"
USERAPI = "https://userapi.rebtel.com"
APP_UUID = "7443a5f6-01a7-4ce7-8e87-c36212fad4f5"
APP_TOKEN = f"application {APP_UUID}"

# instance (session) creation payload, matching the web client
INSTANCE_VERSION = {"os": "web browser", "platform": "web",
                    "application": "Rebtel SPA"}
INSTANCE_TTL = 86400

# signed requests always carry this exact Content-Type — and it is part of
# the string-to-sign, so it must match byte-for-byte.
SIGNED_CONTENT_TYPE = "application/json; charset=UTF-8"

COOKIE_NAME = "SinchAuthSession"

CONFIG_DIR = Path(os.environ.get("REBTEL_HOME", Path.home() / ".rebtel"))
CONFIG_FILE = CONFIG_DIR / "config.json"
CLOCK_CACHE = CONFIG_DIR / "clockdiff.json"

UA = ("Mozilla/5.0 (Linux; Android 16; SM-A165F) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/137.0.0.0 Mobile Safari/537.36")

COMMON_HEADERS = {
    "User-Agent": UA,
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en",
    "Origin": "https://my.rebtel.com",
    "Referer": "https://my.rebtel.com/",
    "sec-ch-ua": '"Chromium";v="137", "Not/A)Brand";v="24"',
    "sec-ch-ua-mobile": "?1",
    "sec-ch-ua-platform": '"Android"',
}

log = logging.getLogger("rebtel")


# ===========================================================================
# Config
# ===========================================================================

@dataclass
class Config:
    number: str = ""             # phone (+country) for PIN login
    pin: str = ""                # 4-digit PIN
    session_raw: str = ""        # the SinchAuthSession cookie value (JSON blob)
    session_id: str = ""
    session_secret: str = ""
    output_dir: str = "."
    discover: bool = False
    verbose: bool = False
    timeout: float = 15.0
    max_retries: int = 4
    concurrency: int = 8

    @classmethod
    def load(cls, a: argparse.Namespace) -> "Config":
        c = cls()
        # config file (lowest precedence)
        if CONFIG_FILE.exists():
            try:
                raw = json.loads(CONFIG_FILE.read_text(encoding="utf-8"))
                c.number = raw.get("number", "") or c.number
                c.pin = str(raw.get("pin", "")) or c.pin
                c.session_raw = raw.get("session", "") or c.session_raw
                c.session_id = raw.get("session_id", "") or c.session_id
                c.session_secret = raw.get("session_secret", "") or c.session_secret
                c.output_dir = raw.get("output_dir", c.output_dir)
            except (json.JSONDecodeError, OSError) as e:
                log.warning("config file unreadable: %s", e)
        # env
        c.number = os.environ.get("REBTEL_NUMBER", c.number)
        c.pin = os.environ.get("REBTEL_PIN", c.pin)
        c.session_raw = os.environ.get("REBTEL_SESSION", c.session_raw)
        c.session_id = os.environ.get("REBTEL_SESSION_ID", c.session_id)
        c.session_secret = os.environ.get("REBTEL_SESSION_SECRET", c.session_secret)
        # CLI (highest)
        if a.number:
            c.number = a.number
        if a.pin:
            c.pin = a.pin
        if a.session:
            c.session_raw = a.session
        if a.session_id:
            c.session_id = a.session_id
        if a.secret:
            c.session_secret = a.secret
        if a.output_dir:
            c.output_dir = a.output_dir
        c.discover = a.discover
        c.verbose = a.verbose
        c.timeout = a.timeout
        c.max_retries = a.max_retries
        c.concurrency = a.concurrency
        return c

    def resolve_session(self) -> tuple[str, str]:
        """Return (sessionId, sessionSecret) from whatever was supplied."""
        sid, secret = self.session_id.strip(), self.session_secret.strip()
        raw = self.session_raw.strip()
        if raw and not (sid and secret):
            # the cookie value may be URL-encoded JSON, possibly "NAME=..." too
            if raw.startswith(COOKIE_NAME + "="):
                raw = raw[len(COOKIE_NAME) + 1:]
            decoded = raw
            for _ in range(3):  # decode nested url-encoding
                if "%" in decoded:
                    decoded = urllib.parse.unquote(decoded)
                else:
                    break
            try:
                obj = json.loads(decoded)
                sid = sid or str(obj.get("sessionId", ""))
                secret = secret or str(obj.get("sessionSecret", ""))
            except (json.JSONDecodeError, ValueError):
                pass
        return sid, secret


# ===========================================================================
# Request signer (exact port of the app.js CryptoJS logic)
# ===========================================================================

class Signer:
    def __init__(self, session_id: str, session_secret: str):
        self.session_id = session_id
        try:
            self.key = base64.b64decode(session_secret)
        except Exception as e:
            raise ValueError(f"sessionSecret is not valid base64: {e}")
        if not self.key:
            raise ValueError("sessionSecret decoded to empty key")

    @staticmethod
    def _body_hash(body: bytes | None) -> str:
        if not body:
            return ""
        return base64.b64encode(hashlib.md5(body).digest()).decode()

    def sign(self, method: str, url: str, timestamp: str,
             content_type: str, body: bytes | None) -> str:
        path = urllib.parse.urlsplit(url).path or "/"
        string_to_sign = (
            method.upper().strip() + "\n"
            + self._body_hash(body) + "\n"
            + (content_type or "") + "\n"
            + "x-timestamp:" + timestamp + "\n"
            + path
        )
        mac = hmac.new(self.key, string_to_sign.encode("utf-8"), hashlib.sha256)
        sig = base64.b64encode(mac.digest()).decode()
        return f"instance {self.session_id}:{sig}"


# ===========================================================================
# Resilient HTTP core (retries + backoff + 429 + never raises)
# ===========================================================================

@dataclass
class Resp:
    ok: bool = False
    status: int = 0
    json: Any = None
    text: str = ""
    error: str = ""
    elapsed: float = 0.0


RETRYABLE = {408, 425, 429, 500, 502, 503, 504}


class Http:
    def __init__(self, cfg: Config):
        self.cfg = cfg
        self.s = requests.Session()
        self.s.headers.update(COMMON_HEADERS)
        ad = HTTPAdapter(pool_connections=cfg.concurrency + 2,
                         pool_maxsize=cfg.concurrency + 2)
        self.s.mount("https://", ad)
        self.stats = {"requests": 0, "retries": 0, "rate_limited": 0}

    def request(self, method: str, url: str, *, headers=None,
                data: bytes | None = None, quiet=False) -> Resp:
        attempts = self.cfg.max_retries + 1
        last = ""
        for i in range(attempts):
            self.stats["requests"] += 1
            t0 = time.monotonic()
            try:
                r = self.s.request(method, url, headers=headers, data=data,
                                   timeout=self.cfg.timeout)
            except requests.exceptions.Timeout:
                last = "timeout"
            except requests.exceptions.ConnectionError as e:
                last = f"connection error: {str(e)[:100]}"
            except requests.exceptions.RequestException as e:
                last = f"request error: {str(e)[:100]}"
            else:
                el = time.monotonic() - t0
                if r.status_code not in RETRYABLE:
                    return self._wrap(r, el)
                if r.status_code == 429:
                    self.stats["rate_limited"] += 1
                last = f"HTTP {r.status_code}"
                if i < attempts - 1:
                    w = self._wait(r, i)
                    if not quiet:
                        log.warning("%s on %s → retry %.1fs (%d/%d)",
                                    last, _p(url), w, i + 1, attempts - 1)
                    self.stats["retries"] += 1
                    time.sleep(w)
                    continue
                return self._wrap(r, el)
            # exception path
            if i < attempts - 1:
                w = self._backoff(i)
                if not quiet:
                    log.warning("%s on %s → retry %.1fs (%d/%d)",
                                last, _p(url), w, i + 1, attempts - 1)
                self.stats["retries"] += 1
                time.sleep(w)
            else:
                return Resp(error=last, elapsed=time.monotonic() - t0)
        return Resp(error=last or "exhausted")

    def get(self, url, **k):
        return self.request("GET", url, **k)

    @staticmethod
    def _wrap(r, el) -> Resp:
        txt = ""
        try:
            txt = r.text or ""
        except Exception:
            pass
        parsed = None
        if "json" in r.headers.get("Content-Type", "") or txt[:1] in ("{", "["):
            try:
                parsed = r.json()
            except (json.JSONDecodeError, ValueError):
                pass
        return Resp(ok=200 <= r.status_code < 300, status=r.status_code,
                    json=parsed, text=txt, elapsed=el)

    def _backoff(self, i):
        return round(random.uniform(0, min(2 ** i, 20)) + 0.3, 2)

    def _wait(self, r, i):
        ra = r.headers.get("Retry-After")
        if ra:
            try:
                return min(float(ra), 60.0)
            except ValueError:
                pass
        return self._backoff(i)


def _p(url):
    return urllib.parse.urlsplit(url).path


# ===========================================================================
# Clock sync
# ===========================================================================

def sync_clock(http: Http) -> float:
    """
    Return offset (seconds) to add to local time so x-timestamp matches
    server time. Falls back to 0 on any failure.
    """
    r = http.get(f"{BASEAPI}/v1/timestamp",
                 headers={**COMMON_HEADERS, "Authorization": APP_TOKEN},
                 quiet=True)
    if not r.ok:
        log.info("clock sync skipped (%s); using local time", r.status or r.error)
        return 0.0
    server_ms = None
    if isinstance(r.json, dict):
        for k in ("timestamp", "time", "now", "serverTime", "epoch"):
            if k in r.json:
                server_ms = r.json[k]
                break
    elif isinstance(r.json, (int, float)):
        server_ms = r.json
    elif r.text.strip().isdigit():
        server_ms = int(r.text.strip())
    if server_ms is None:
        return 0.0
    try:
        server_ms = float(server_ms)
        if server_ms < 1e12:       # seconds → ms
            server_ms *= 1000.0
        offset = (server_ms / 1000.0) - time.time()
        log.info("clock offset: %+.2fs", offset)
        return offset
    except (TypeError, ValueError):
        return 0.0


def iso_ts(offset: float) -> str:
    t = datetime.fromtimestamp(time.time() + offset, tz=timezone.utc)
    return t.strftime("%Y-%m-%dT%H:%M:%S.") + f"{t.microsecond // 1000:03d}Z"


# ===========================================================================
# Headless login (number + PIN)  — reverse-engineered from app.js
#   1. normalize phone      GET  baseapi/v1/phonenumbers/normalize
#   2. authenticate w/ PIN  POST userapi/v2/users/number/<endpoint>/authentication
#   3. create instance      POST baseapi/v1/instance/   (Authorization: user <tok>)
#   -> returns {id, secret} = sessionId + sessionSecret
# ===========================================================================

class LoginError(Exception):
    pass


def _app_headers() -> dict:
    return {**COMMON_HEADERS,
            "Authorization": APP_TOKEN,
            "Content-Type": SIGNED_CONTENT_TYPE}


def normalize_number(http: Http, number: str) -> str:
    """Return Rebtel's canonical endpoint for a phone number (or the input)."""
    num = number.strip()
    if num.startswith("00"):
        num = "+" + num[2:]
    url = f"{BASEAPI}/v1/phonenumbers/normalize?number={urllib.parse.quote(num)}"
    r = http.get(url, headers=_app_headers(), quiet=True)
    if r.ok and isinstance(r.json, dict):
        ep = r.json.get("endpoint") or r.json.get("number")
        if ep:
            log.info("normalized %s → %s", num, ep)
            return str(ep)
    log.info("normalize unavailable (%s); using number as-is", r.status or r.error)
    return num


def login_with_pin(http: Http, number: str, pin: str,
                   clock_offset: float = 0.0,
                   ttl: int = INSTANCE_TTL) -> tuple[str, str]:
    """Run the 3-step login chain. Returns (sessionId, sessionSecret)."""
    endpoint = normalize_number(http, number)

    # step 2 — PIN authentication (app token, timestamped)
    auth_url = f"{USERAPI}/v2/users/number/{urllib.parse.quote(endpoint)}/authentication"
    body = json.dumps({"password": pin, "voucher": None}).encode()
    auth_headers = {**_app_headers(), "X-Timestamp": iso_ts(clock_offset)}
    r = http.request("POST", auth_url, headers=auth_headers, data=body, quiet=True)
    if r.status == 401 or r.status == 403:
        raise LoginError("PIN rejected (wrong number or PIN, or account locked)")
    if r.status == 429:
        raise LoginError("rate limited (429) — wait a minute and retry")
    if not r.ok:
        raise LoginError(f"authentication failed: {r.status or r.error} "
                         f"{(r.text or '')[:160]}")
    body_json = r.json if isinstance(r.json, dict) else {}
    user_token = (body_json.get("authorization")
                  or (body_json.get("data", {}) or {}).get("authorization"))
    if not user_token:
        raise LoginError(f"no authorization token in response: "
                         f"{json.dumps(body_json)[:200]}")
    log.info("PIN accepted — got user token")

    # step 3 — create instance (session)
    inst_url = f"{BASEAPI}/v1/instance/"
    inst_body = json.dumps({"version": INSTANCE_VERSION,
                            "expiresIn": ttl}).encode()
    headers = {**COMMON_HEADERS,
               "Authorization": f"user {user_token}",
               "Content-Type": SIGNED_CONTENT_TYPE,
               "X-Timestamp": iso_ts(clock_offset)}
    r = http.request("POST", inst_url, headers=headers, data=inst_body, quiet=True)
    if not r.ok:
        raise LoginError(f"instance creation failed: {r.status or r.error} "
                         f"{(r.text or '')[:160]}")
    inst = r.json if isinstance(r.json, dict) else {}
    src = inst.get("data") if isinstance(inst.get("data"), dict) else inst
    sid = str(src.get("id") or src.get("sessionId") or "")
    secret = str(src.get("secret") or src.get("sessionSecret") or "")
    if not sid or not secret:
        raise LoginError(f"no id/secret in instance response: "
                         f"{json.dumps(inst)[:200]}")
    log.info("session established — id %s", sid)
    return sid, secret


# ===========================================================================
# Signed API client
# ===========================================================================

class RebtelAPI:
    def __init__(self, http: Http, signer: Signer, clock_offset: float):
        self.http = http
        self.signer = signer
        self.offset = clock_offset

    def get(self, url: str, quiet=False) -> Resp:
        ts = iso_ts(self.offset)
        auth = self.signer.sign("GET", url, ts, SIGNED_CONTENT_TYPE, None)
        headers = {
            **COMMON_HEADERS,
            "Authorization": auth,
            "Content-Type": SIGNED_CONTENT_TYPE,
            "X-Timestamp": ts,
        }
        return self.http.get(url, headers=headers, quiet=quiet)

    def post(self, url: str, body_obj, quiet=False) -> Resp:
        ts = iso_ts(self.offset)
        body = json.dumps(body_obj, separators=(",", ":")).encode()
        auth = self.signer.sign("POST", url, ts, SIGNED_CONTENT_TYPE, body)
        headers = {
            **COMMON_HEADERS,
            "Authorization": auth,
            "Content-Type": SIGNED_CONTENT_TYPE,
            "X-Timestamp": ts,
        }
        return self.http.request("POST", url, headers=headers, data=body, quiet=quiet)


# ===========================================================================
# Offers + purchases  (confirmed from the checkout capture)
#   calculate -> paymentconfig -> Braintree tokenize -> POST /v4/order/
# ===========================================================================

ORDERAPI = "https://orderapi.rebtel.com"
SALESAPI = "https://salesapi.rebtel.com"
BRAINTREE_GQL = "https://payments.braintree-api.com/graphql"
BRAINTREE_VERSION = "2018-05-10"
CARD_PROVIDER_ID = "3001"                      # braintree-card
CALCULATE_URL     = ORDERAPI + "/v2/order/calculate/{cur}?locale=en-US"
PAYMENTCONFIG_URL = ORDERAPI + "/v1/order/paymentconfiguration?providerId={pid}"
ORDER_URL         = ORDERAPI + "/v4/order/"
PRODUCT_LIST_URLS = [SALESAPI + "/v1/product/payg", SALESAPI + "/v1/products"]  # best-effort
TOKENIZE_MUTATION = (
    "mutation TokenizeCreditCard($input: TokenizeCreditCardInput!) { "
    "tokenizeCreditCard(input: $input) { token creditCard { bin brandCode last4 "
    "cardholderName expirationMonth expirationYear binData { prepaid healthcare debit "
    "durbinRegulated commercial payroll issuingBank countryOfIssuance productId "
    "business consumer purchase corporate } } } }"
)


RAW = False   # set by --raw: dump the full Rebtel response for each buy-path call


def _show_raw(label, resp, force=False):
    """Print the raw Rebtel/Braintree response body for a call."""
    if not (RAW or force):
        return
    if isinstance(resp.json, (dict, list)):
        body = json.dumps(resp.json, indent=2, ensure_ascii=False)
    else:
        body = resp.text or ""
    print("  " + C.cyan(C.bold(f"[rebtel] {label} → HTTP {resp.status or resp.error}")))
    print(C.dim("  " + (body[:4000] if body.strip() else "(empty body)")))


def _price(p) -> str:
    return (p.get("productPrice") or {}).get("formatted", "?")


def get_products(api: "RebtelAPI") -> list:
    for url in PRODUCT_LIST_URLS:
        r = api.get(url, quiet=True)
        if r.ok and r.json is not None:
            items = r.json.get("products") if isinstance(r.json, dict) else r.json
            if isinstance(items, list) and items:
                return items
    return []


def filter_products(products, country="", category=""):
    c, cat = country.strip().upper(), category.strip().lower()
    out = []
    for p in products:
        tc = (p.get("targetedCountry") or "").upper()
        tcs = [str(x).upper() for x in (p.get("targetedCountries") or []) if x]
        if c and tc != c and c not in tcs:
            continue
        if cat and not any(cat in str(x).lower() for x in p.get("categories", [])):
            continue
        out.append(p)
    return out


def print_products(products):
    if not products:
        print("  " + C.dim("(no matching offers)"))
        return
    print("\n  " + C.dim(f"{'ID':>6}  {'PRICE':>7}  CC  NAME"))
    for p in products[:60]:
        cc = p.get("targetedCountry") or "--"
        print(f"  {C.bold(str(p.get('productId', '?')).rjust(6))}  "
              f"{_price(p):>7}  {cc:<3} {str(p.get('name', ''))[:40]}")
    if len(products) > 60:
        print("  " + C.dim(f"… +{len(products) - 60} more (filter by country/category)"))


# ---- Braintree headless nonce --------------------------------------------

def _maybe_decode_clienttoken(v: str):
    """A Braintree clientToken is base64(JSON) holding authorizationFingerprint."""
    for dec in (base64.b64decode, base64.urlsafe_b64decode):
        try:
            obj = json.loads(dec(v + "=" * (-len(v) % 4)))
            if isinstance(obj, dict) and obj.get("authorizationFingerprint"):
                return obj["authorizationFingerprint"]
        except (ValueError, json.JSONDecodeError, TypeError):
            continue
    return None


def _find_braintree_token(obj):
    """Dig the Braintree Bearer out, through the common nesting:
    {"configuration": "{\"ClientToken\":\"<b64>\"}"}  -> ClientToken -> authorizationFingerprint."""
    found = [None]

    def walk(o, depth=0):
        if found[0] or depth > 8:
            return
        if isinstance(o, str):
            s = o.strip()
            if s.startswith("eyJ") and s.count(".") == 2 and len(s) > 40:
                found[0] = s; return                      # bare fingerprint JWT
            if s.startswith("{") and ("ClientToken" in s or "authorizationFingerprint" in s):
                try:                                       # value is itself a JSON blob
                    walk(json.loads(s), depth + 1)
                except json.JSONDecodeError:
                    pass
            return
        if isinstance(o, dict):
            for k, v in o.items():
                lk = k.lower()
                if lk == "authorizationfingerprint" and isinstance(v, str) and v.startswith("eyJ"):
                    found[0] = v; return
                if lk == "clienttoken" and isinstance(v, str):
                    dec = _maybe_decode_clienttoken(v)
                    if dec:
                        found[0] = dec; return
                walk(v, depth + 1)
        elif isinstance(o, list):
            for x in o:
                walk(x, depth + 1)
    walk(obj)
    return found[0]


def get_braintree_auth(api: "RebtelAPI", provider_id=CARD_PROVIDER_ID):
    r = api.get(PAYMENTCONFIG_URL.format(pid=provider_id), quiet=True)
    _show_raw("paymentconfiguration", r)
    if not r.ok:
        return None, f"HTTP {r.status or r.error}"
    return _find_braintree_token(r.json), r.json


def mint_nonce(http: Http, bearer: str, card: dict):
    body = {
        "clientSdkMetadata": {"source": "client", "integration": "custom",
                              "sessionId": str(uuid4())},
        "query": TOKENIZE_MUTATION,
        "variables": {"input": {"creditCard": {
            "number": card["number"], "expirationMonth": card["exp_month"],
            "expirationYear": card["exp_year"], "cvv": card["cvv"],
            "cardholderName": card.get("name", "")}, "options": {"validate": False}}},
        "operationName": "TokenizeCreditCard",
    }
    r = http.request("POST", BRAINTREE_GQL, data=json.dumps(body).encode(), headers={
        **COMMON_HEADERS, "Authorization": f"Bearer {bearer}",
        "Braintree-Version": BRAINTREE_VERSION, "Content-Type": "application/json"},
        quiet=True)
    _show_raw("braintree tokenize", r)
    if not r.ok or not isinstance(r.json, dict):
        return None, f"HTTP {r.status or r.error}"
    if r.json.get("errors"):
        return None, json.dumps(r.json["errors"])[:160]
    tok = r.json.get("data", {}).get("tokenizeCreditCard", {})
    return tok.get("token"), tok.get("creditCard", {})


def headless_nonce(api: "RebtelAPI", card: dict, provider_id=CARD_PROVIDER_ID):
    print("  " + C.dim("fetching Braintree config…"))
    bearer, cfg = get_braintree_auth(api, provider_id)
    if not bearer:
        print("  " + C.red(f"[!] no Braintree token in payment config ({cfg})"))
        return None, None
    print("  " + C.dim("tokenizing card…"))
    nonce, meta = mint_nonce(api.http, bearer, card)
    if not nonce:
        print("  " + C.red(f"[!] tokenize failed: {meta}"))
        return None, None
    print("  " + C.green(f"[+] nonce minted: {nonce[:18]}…"))
    return nonce, meta


# ---- order build / preview / place ---------------------------------------

def calculate_order(api: "RebtelAPI", product: dict) -> Resp:
    cur = (product.get("productPrice") or {}).get("currencyId", "USD")
    return api.post(CALCULATE_URL.format(cur=cur),
                    {"items": [{"itemId": product.get("productId"), "type": "product"}]},
                    quiet=True)


# Rebtel card-brand -> method id (from the account's paymentMethods list, provider 3001).
# Note: there is NO Discover here — Rebtel only lists visa/mc/amex/diners/CB/maestro.
CARD_METHOD_IDS = {"visa": 1, "mastercard": 2, "mc": 2, "amex": 3, "americanexpress": 3,
                   "diners": 4, "dinersclub": 4, "cartebancaire": 9,
                   "maestro": 11, "maestrouk": 11}


def build_order_payload(product, nonce=None, email="", name="",
                        vat_country="ZA", card_meta=None, address=None) -> dict:
    price = product.get("productPrice", {})
    amount = {"currencyId": price.get("currencyId"), "amount": price.get("amount"),
              "formatted": price.get("formatted")}
    item = {"itemId": product.get("productId"), "type": "product",
            "name": product.get("name", ""), "description": "", "amount": amount,
            "discountDays": product.get("discountDays", 0),
            "validForPeriod": product.get("validForPeriod", 0),
            "productType": product.get("productType", "payg"),
            "offeredAsSubscription": product.get("offeredAsSubscription", False),
            "minutes": product.get("minutes", 0)}
    payload = {"nonce": nonce or "<BRAINTREE_NONCE_REQUIRED>"}
    if card_meta:
        last4 = card_meta.get("last4") or ""
        payload.update({
            "details": {"cardholderName": card_meta.get("cardholderName", name),
                        "expirationMonth": card_meta.get("expirationMonth"),
                        "expirationYear": card_meta.get("expirationYear"),
                        "bin": card_meta.get("bin"), "cardType": card_meta.get("brandCode"),
                        "lastFour": last4, "lastTwo": last4[-2:]},
            "description": f"ending in {last4[-2:]}", "type": "CreditCard",
            "binData": card_meta.get("binData", {})})
    brand = (card_meta or {}).get("brandCode", "")
    method_id = CARD_METHOD_IDS.get(brand.lower().replace(" ", ""), 1)   # 1 if unknown brand
    return {"items": [item], "legacy": True, "vatCountry": vat_country, "vatPercent": None,
            "totalAmountWithoutVat": amount,
            "payment": {"account": "calling", "paymentSource": "ManualCSE",
                        "email": email, "name": name, "enableAutoPurchase": False,
                        "payload": payload, "method": {"id": method_id},
                        "provider": {"id": CARD_PROVIDER_ID},
                        "preferredBrand": (card_meta or {}).get("brandCode", "").lower() or None,
                        "address": address or {},          # server requires a billing country
                        "saveCreditCard": 1}}


def preview_order(api: "RebtelAPI", product: dict):
    print("\n" + C.dim("  " + "─" * 54))
    print("  " + C.bold("PURCHASE PREVIEW") + C.dim("  (DRY RUN — nothing is charged)"))
    print(f"  Product : {product.get('name')}  [{product.get('productId')}]")
    print(f"  Price   : {C.green(_price(product))}")
    q = calculate_order(api, product)
    _show_raw("calculate", q)
    if q.ok and isinstance(q.json, dict):
        tot = q.json.get("totalAmount") or q.json.get("totalAmountWithoutVat") or {}
        print(f"  Quote   : total {tot.get('formatted', '?')}   VAT {q.json.get('vatPercent', '-')}")
    else:
        print(f"  Quote   : {C.yellow('calculate ' + str(q.status or q.error))}")
    print("  " + C.dim("payload that WOULD POST to /v4/order/:"))
    print("    " + C.dim(json.dumps(build_order_payload(product))[:300] + "…"))
    print(C.dim("  " + "─" * 54))


def place_order(api: "RebtelAPI", product, nonce, email, name, card_meta=None, address=None):
    print("\n" + C.red("  " + "!" * 54))
    print("  " + C.bold(C.red("LIVE PURCHASE — this charges a real payment method.")))
    print(f"  {product.get('name')}  for  {C.bold(_price(product))}")
    print(C.red("  " + "!" * 54))
    if _prompt("  type BUY to confirm (anything else aborts): ") != "BUY":
        print("  aborted.")
        return False, {}
    r = api.post(ORDER_URL, build_order_payload(product, nonce=nonce, email=email,
                                                name=name, card_meta=card_meta,
                                                address=address), quiet=True)
    _show_raw("POST /v4/order/", r, force=True)      # the order response always shows in full
    if not r.ok:
        print("  " + C.red(f"[!] order rejected: {r.status or r.error} {(r.text or '')[:160]}"))
        return False, {}
    oj = r.json if isinstance(r.json, dict) else {}
    print("  " + C.dim(f"order registered (HTTP {r.status}) — id "
                       f"{oj.get('id') or oj.get('orderId') or '?'}"))
    return True, oj


def _scan_status(obj, out=None):
    """Collect any status / state / result / decline / error fields, however nested."""
    out = {} if out is None else out
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(v, (str, int, bool)) and v != "" and any(
                    t in k.lower() for t in ("status", "state", "result", "decline",
                                             "error", "reason", "paid", "message", "code")):
                out.setdefault(k, v)
            else:
                _scan_status(v, out)
    elif isinstance(obj, list):
        for x in obj:
            _scan_status(x, out)
    return out


def _confirm_balance(api: "RebtelAPI", label=""):
    """Re-read the calling account so a purchase can be verified."""
    r = api.get(ENDPOINTS["calling_accounts"], quiet=True)
    acct = {}
    if isinstance(r.json, dict):
        acct = r.json.get("account", r.json)
    if isinstance(acct, dict) and (acct.get("moneyBalance") or acct.get("rebtelCredit")):
        mb = (acct.get("moneyBalance") or {}).get("formatted", "-")
        rc = (acct.get("rebtelCredit") or {}).get("amount", {}).get("formatted", "-")
        print("  " + C.green(C.bold(f"[balance] money {mb}   credit {rc}"))
              + (C.dim(f"   {label}") if label else ""))
    else:
        print("  " + C.yellow(f"[balance] couldn't read it back ({r.status or r.error})"))


def _acct(j):
    return j.get("account", j) if isinstance(j, dict) else {}


def _fetch_calling(api: "RebtelAPI") -> dict:
    r = api.get(ENDPOINTS["calling_accounts"], quiet=True)
    return r.json if isinstance(r.json, dict) else {}


def _money_total(j) -> float:
    a = _acct(j)
    total = 0.0
    mb = a.get("moneyBalance") or {}
    if isinstance(mb.get("amount"), (int, float)):
        total += mb["amount"]
    rc = (a.get("rebtelCredit") or {}).get("amount") or {}
    if isinstance(rc.get("amount"), (int, float)):
        total += rc["amount"]
    return total


def _bal_str(j) -> str:
    a = _acct(j)
    mb = (a.get("moneyBalance") or {}).get("formatted", "-")
    rc = (a.get("rebtelCredit") or {}).get("amount", {}).get("formatted", "-")
    return f"money {mb}, credit {rc}"


def report_payment(order_json, before, after):
    """Print a plain verdict: SUCCESSFUL / DECLINED / ERROR / PENDING / NOT CREDITED."""
    gained = _money_total(after) - _money_total(before)
    st = _scan_status(order_json)
    blob = (json.dumps(st) + " " + json.dumps(order_json)).lower()
    if gained > 0.0001:
        print("  " + C.green(C.bold("✓ PAYMENT SUCCESSFUL"))
              + C.green(f" — credited. Balance now {_bal_str(after)}"))
        return
    if "declin" in blob:
        color, msg = C.red, "✗ DECLINED — the card was declined"
    elif "insufficient" in blob:
        color, msg = C.red, "✗ DECLINED — insufficient funds"
    elif any(w in blob for w in ("processor", "gateway", "processingerror",
                                 "error processing", "paymenterror", "cvv", "avs")):
        color, msg = C.red, "✗ PAYMENT ERROR — error processing payment"
    elif "fail" in blob:
        color, msg = C.red, "✗ PAYMENT FAILED"
    elif any(w in blob for w in ("pending", "processing", "authoriz", "await", "inprogress")):
        color, msg = C.yellow, "… PENDING — not settled yet; re-check balance (menu 1) shortly"
    elif "error" in blob:
        color, msg = C.red, "✗ PAYMENT ERROR — error processing payment"
    else:
        color, msg = C.red, "✗ NOT CREDITED — order created but the payment did not complete"
    print("  " + color(C.bold(msg)))
    print("  " + C.dim(f"balance unchanged: {_bal_str(after)}"))
    if st:
        print("  " + C.dim("status: " + ", ".join(f"{k}={v}" for k, v in st.items())))


def prompt_card(name=""):
    num = getpass.getpass("  card number: ").replace(" ", "").strip()
    if not num:
        return None
    mm, _, yy = _prompt("  expiry MM/YY: ").partition("/")
    yy = yy.strip()
    return {"number": num, "exp_month": mm.strip().zfill(2),
            "exp_year": ("20" + yy) if len(yy) == 2 else yy,
            "cvv": getpass.getpass("  CVV: ").strip(), "name": name}


def prompt_address():
    """Billing address — the order needs at least a valid countryId."""
    country = _prompt("  billing country (ISO-2, e.g. ZA): ").strip().upper()
    if not country:
        return None
    return {"countryId": country,
            "zip": _prompt("  postal / zip code: ").strip(),
            "city": _prompt("  city: ").strip(),
            "address": _prompt("  street address: ").strip(),
            "stateId": _prompt("  state / province code (blank if n/a): ").strip()}


# ===========================================================================
# Data model + endpoint registry
# ===========================================================================

@dataclass
class AccountData:
    scraped_at: str = ""
    session_id: str = ""
    sections: dict = field(default_factory=dict)   # name -> parsed JSON
    balance: str = ""
    currency: str = ""
    errors: list = field(default_factory=list)
    telemetry: dict = field(default_factory=dict)

    def err(self, where, msg):
        self.errors.append({"section": where, "error": str(msg)})
        log.debug("error[%s]: %s", where, msg)


# confirmed real endpoints (host + path), GET — all verified live
ENDPOINTS = {
    "user":            "https://proxyapi.rebtel.com/v1/user",
    "user_detail":     "https://userapi.rebtel.com/v1/user/",
    "calling_accounts":"https://userapi.rebtel.com/v2/account/user/accounts/calling",
    "all_accounts":    "https://userapi.rebtel.com/v2/account/user/accounts",
    "statistics":      "https://proxyapi.rebtel.com/v1/user/statistics",
    "activity":        "https://userapi.rebtel.com/v1/userfeed/all/50",  # calls + transactions
    "numbers":         "https://userapi.rebtel.com/v2/user/numbers/true",
    "identities":      "https://userapi.rebtel.com/v1/user/identities",
    "payment_methods": "https://orderapi.rebtel.com/v4/order/paymentmethods",
    "welcome_offer":   "https://salesapi.rebtel.com/v1/product/welcomeOffer",
}

# extra candidates probed only with --discover
DISCOVER_EXTRA = {
    "payg_products": "https://salesapi.rebtel.com/v1/product/payg",
    "referral":      "https://userapi.rebtel.com/v1/referral/user",
}


def _find_balance(obj: Any) -> tuple[str, str]:
    """Walk a parsed payload looking for a balance/credit + currency."""
    found = {"bal": "", "cur": ""}

    def walk(o):
        if found["bal"]:
            return
        if isinstance(o, dict):
            for k, v in o.items():
                lk = k.lower()
                if not found["bal"] and lk in (
                        "balance", "credit", "credits", "amount",
                        "worldcredits", "callingcredit"):
                    if isinstance(v, (int, float, str)):
                        found["bal"] = str(v)
                if not found["cur"] and lk in ("currency", "currencycode"):
                    found["cur"] = str(v)
            for v in o.values():
                walk(v)
        elif isinstance(o, list):
            for v in o:
                walk(v)

    walk(obj)
    return found["bal"], found["cur"]


# ===========================================================================
# Scrape
# ===========================================================================

def scrape(api: RebtelAPI, cfg: Config, data: AccountData):
    targets = dict(ENDPOINTS)
    if cfg.discover:
        targets.update(DISCOVER_EXTRA)

    log.info("Fetching %d endpoints (%d threads)…", len(targets), cfg.concurrency)

    def fetch(name, url):
        return name, url, api.get(url, quiet=True)

    with ThreadPoolExecutor(max_workers=cfg.concurrency) as ex:
        futs = [ex.submit(fetch, n, u) for n, u in targets.items()]
        for f in as_completed(futs):
            name, url, r = f.result()
            if r.ok and r.json is not None:
                data.sections[name] = r.json
                log.info("  ✓ %-16s %s", name, _p(url))
            elif r.ok:
                data.sections[name] = {"_raw": r.text[:2000]}
                log.info("  ✓ %-16s %s (non-JSON)", name, _p(url))
            else:
                data.err(name, f"{_p(url)} → {r.status or r.error}")
                log.info("  ✗ %-16s %s → %s", name, _p(url), r.status or r.error)

    # balance: prefer the rich moneyBalance object on the calling account
    ca = data.sections.get("calling_accounts")
    acct = ca.get("account") if isinstance(ca, dict) else None
    if isinstance(acct, dict):
        mb = acct.get("moneyBalance") or {}
        if isinstance(mb, dict) and mb.get("amount") is not None:
            data.balance = mb.get("formatted") or str(mb.get("amount"))
            data.currency = mb.get("currencyId", acct.get("currency", ""))
            log.info("balance: %s (calling account)", data.balance)
    # fallback: scan other sections
    if not data.balance:
        for name in ("user", "user_detail", "statistics", "all_accounts"):
            if name in data.sections:
                b, c = _find_balance(data.sections[name])
                if b:
                    data.balance, data.currency = b, c
                    log.info("balance: %s %s (from %s)", b, c, name)
                    break


# ===========================================================================
# Output
# ===========================================================================

def _safe_label(label: str) -> str:
    return re.sub(r"[^0-9A-Za-z._+-]", "_", label or "account").strip("_") or "account"


def save(data: AccountData, out_dir: str, label: str = "") -> str:
    p = Path(out_dir)
    p.mkdir(parents=True, exist_ok=True)
    tag = f"{_safe_label(label)}_" if label else ""
    fn = p / f"rebtel_{tag}{datetime.now():%Y%m%d_%H%M%S}.json"
    fn.write_text(json.dumps(asdict(data), indent=2, ensure_ascii=False),
                  encoding="utf-8")
    return str(fn)


class C:
    """ANSI colour helper — no-ops when output isn't a TTY or NO_COLOR is set."""
    _on = sys.stdout.isatty() and os.environ.get("NO_COLOR") is None \
        and os.environ.get("TERM") != "dumb"

    @classmethod
    def _w(cls, code, s):
        return f"\033[{code}m{s}\033[0m" if cls._on else str(s)

    @classmethod
    def bold(cls, s):   return cls._w("1", s)
    @classmethod
    def dim(cls, s):    return cls._w("2", s)
    @classmethod
    def red(cls, s):    return cls._w("31", s)
    @classmethod
    def green(cls, s):  return cls._w("32", s)
    @classmethod
    def yellow(cls, s): return cls._w("33", s)
    @classmethod
    def blue(cls, s):   return cls._w("34", s)
    @classmethod
    def cyan(cls, s):   return cls._w("36", s)


def _g(obj, *path, default=None):
    """Safe nested getter: _g(d, 'a', 'b') → d['a']['b'] or default."""
    cur = obj
    for key in path:
        if isinstance(cur, dict) and key in cur:
            cur = cur[key]
        else:
            return default
    return cur


def _hdr(title: str):
    print("\n" + C.bold(C.cyan(f"  {title}")))


def summary(data: AccountData):
    s = data.sections
    W = 60
    line = C.dim("  " + "─" * W)

    # ---- header -------------------------------------------------------
    print("\n" + C.bold(C.cyan("╔" + "═" * (W + 2) + "╗")))
    print(C.bold(C.cyan("║")) + C.bold(f"  REBTEL ACCOUNT{' ' * (W - 13)}")
          + C.bold(C.cyan("║")))
    print(C.bold(C.cyan("╚" + "═" * (W + 2) + "╝")))

    user = s.get("user", {}) if isinstance(s.get("user"), dict) else {}
    detail = s.get("user_detail", {}) if isinstance(s.get("user_detail"), dict) else {}
    numbers = s.get("numbers") if isinstance(s.get("numbers"), list) else []
    primary = user.get("primaryNumber") or (numbers[0].get("formatted") if numbers else "")
    country = user.get("countryId") or _g(detail, "profile", "localization", "countryId", default="")
    created = (user.get("created") or "")[:10]
    uid = user.get("id") or detail.get("id") or ""

    def row(label, value):
        if value not in (None, "", []):
            print(f"  {C.dim(label.ljust(11))}{value}")

    row("Account", f"{C.bold(primary)}   {C.dim(f'{country} · {data.currency}')}" if primary else "")
    row("User ID", f"{uid}   {C.dim('created ' + created) if created else ''}")
    row("Balance", C.green(C.bold(data.balance or 'N/A')) + f" {data.currency}")

    # bonus buckets (free minutes etc.)
    acct = _g(s, "calling_accounts", "account", default={})
    for b in (acct.get("buckets") or []):
        bal = _g(b, "balance", "formatted", default="")
        desc = b.get("description", "bonus")
        exp = ""
        chs = b.get("charges") or []
        if chs:
            exp = (chs[0].get("expires") or "")[:10]
        row("Bonus", f"{C.yellow(bal)}  {C.dim(desc + (' · expires ' + exp if exp else ''))}")

    # ---- numbers ------------------------------------------------------
    if numbers:
        _hdr("NUMBERS")
        for n in numbers:
            tags = []
            if n.get("primary"): tags.append("primary")
            if n.get("verified"): tags.append(C.green("verified"))
            flags = (n.get("numberType") or n.get("type") or "")
            print(f"    {C.bold(n.get('formatted') or n.get('endpoint',''))}"
                  f"  {C.dim(flags)}  {' · '.join(tags)}")
            acc = _g(n, "didGroup", "accessNumberLocalFormatted", default="")
            if acc:
                print(f"      {C.dim('access: ' + acc)}")

    # ---- identities ---------------------------------------------------
    ids = s.get("identities") if isinstance(s.get("identities"), list) else \
          (detail.get("identities") or [])
    if ids:
        _hdr("IDENTITIES")
        for it in ids:
            mark = C.green("✓") if it.get("verified") else C.red("✗")
            print(f"    {mark} {C.dim(it.get('type','').ljust(7))} {it.get('endpoint','')}")

    # ---- payment methods ---------------------------------------------
    pm = s.get("payment_methods", {})
    if isinstance(pm, dict):
        methods = pm.get("paymentMethods") or []
        saved = pm.get("savedCreditCards") or []
        if methods or saved:
            _hdr(f"PAYMENT METHODS  {C.dim(f'({len(methods)} available · {len(saved)} saved)')}")
            names = sorted({_g(m, "method", "name", default="?") for m in methods})
            if names:
                print("    " + C.dim(", ".join(names)))
            for card in saved:
                print(f"    {C.bold('saved:')} {json.dumps(card)[:80]}")

    # ---- activity (calls + transactions) -----------------------------
    act = s.get("activity")
    if act is not None:
        items = _g(act, "userFeedItems", default=act if isinstance(act, list) else [])
        if isinstance(items, dict):
            items = list(items.values())
        _hdr(f"ACTIVITY  {C.dim('(calls + recharges)')}")
        if not items:
            print("    " + C.dim("no activity yet"))
        else:
            for it in (items[:20] if isinstance(items, list) else []):
                when = (it.get("timestamp") or it.get("date") or it.get("created") or "")[:19]
                kind = it.get("type") or it.get("itemType") or "item"
                print(f"    {C.dim(when):<22} {kind}  {C.dim(json.dumps(it)[:60])}")
            if isinstance(items, list) and len(items) > 20:
                print("    " + C.dim(f"… +{len(items) - 20} more (see JSON)"))

    # ---- statistics ---------------------------------------------------
    stats = s.get("statistics", {})
    if isinstance(stats, dict):
        cc = stats.get("calledCountries")
        if cc is not None:
            _hdr("STATISTICS")
            if cc:
                print("    called countries: " + ", ".join(str(x) for x in cc[:20]))
            else:
                print("    " + C.dim("no call statistics yet"))

    # ---- warnings -----------------------------------------------------
    if data.errors:
        _hdr("WARNINGS")
        for e in data.errors:
            print(f"    {C.yellow('!')} {C.dim('[' + e['section'] + ']')} {e['error']}")

    # ---- footer -------------------------------------------------------
    t = data.telemetry or {}
    http = t.get("http", {})
    foot = (f"  {C.green('✓')} {len(data.sections)} sections · "
            f"{len(data.errors)} warnings · "
            f"{C.dim(str(t.get('total_s', '?')) + 's')}")
    if t:
        foot += C.dim(f"  (login {t.get('login_s', 0)}s · "
                      f"{http.get('requests', 0)} reqs · "
                      f"{http.get('retries', 0)} retries)")
    print("\n" + line)
    print(foot)
    print(line)


# ===========================================================================
# Per-account processor (used by single, bulk and interactive modes)
# ===========================================================================

@dataclass
class Account:
    """One account to scrape: either number+pin, or a ready session."""
    label: str = ""
    number: str = ""
    pin: str = ""
    session_id: str = ""
    session_secret: str = ""

    def display(self) -> str:
        return self.label or self.number or self.session_id or "account"


@dataclass
class Result:
    account: str = ""
    ok: bool = False
    balance: str = ""
    currency: str = ""
    sections: int = 0
    errors: int = 0
    path: str = ""
    message: str = ""


def process_account(cfg: Config, acct: Account) -> tuple[AccountData | None, Result]:
    """Log in (or reuse session), scrape, save. Never raises."""
    res = Result(account=acct.display())
    http = Http(cfg)
    t_start = time.monotonic()
    t_login = 0.0

    # clock first — X-Timestamp is required even during login
    t0 = time.monotonic()
    offset = sync_clock(http)
    t_clock = round(time.monotonic() - t0, 2)

    sid, secret = acct.session_id.strip(), acct.session_secret.strip()
    if not (sid and secret):
        if acct.number and acct.pin:
            if not re.match(r"^\d{4}$", acct.pin):
                res.message = "PIN must be exactly 4 digits"
                log.error("[!] %s: %s", acct.display(), res.message)
                return None, res
            log.info("Logging in as %s…", acct.number)
            t0 = time.monotonic()
            try:
                sid, secret = login_with_pin(http, acct.number, acct.pin, offset)
            except LoginError as e:
                res.message = f"login failed: {e}"
                log.error("[!] %s: %s", acct.display(), res.message)
                return None, res
            t_login = round(time.monotonic() - t0, 2)
        else:
            res.message = "no credentials"
            return None, res

    try:
        signer = Signer(sid, secret)
    except ValueError as e:
        res.message = f"bad session secret: {e}"
        log.error("[!] %s: %s", acct.display(), res.message)
        return None, res

    data = AccountData(scraped_at=datetime.now().isoformat(), session_id=sid)
    api = RebtelAPI(http, signer, offset)

    t0 = time.monotonic()
    scrape(api, cfg, data)
    t_scrape = round(time.monotonic() - t0, 2)

    data.telemetry = {
        "login_s": t_login, "clock_s": t_clock, "scrape_s": t_scrape,
        "total_s": round(time.monotonic() - t_start, 2),
        "clock_offset_s": round(offset, 2), "http": http.stats,
    }
    path = save(data, cfg.output_dir, label=acct.number or acct.display())

    res.ok = bool(data.sections)
    res.balance, res.currency = data.balance, data.currency
    res.sections, res.errors = len(data.sections), len(data.errors)
    res.path = path
    if not res.ok:
        res.message = "no data (session expired / secret wrong?)"
    return data, res


# ===========================================================================
# Bulk input parsing
# ===========================================================================

def parse_bulk_lines(lines: list[str]) -> list[Account]:
    """
    Parse accounts from lines. Accepted per line:
        +27XXXXXXXXX,1234           number,pin
        +27XXXXXXXXX:1234           number:pin
        +27XXXXXXXXX 1234           number pin
        session=<SinchAuthSession value>
    Blank lines and lines starting with # are ignored.
    """
    accts: list[Account] = []
    for raw in lines:
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.lower().startswith("session="):
            val = line.split("=", 1)[1].strip()
            c = Config(session_raw=val)
            sid, secret = c.resolve_session()
            if sid and secret:
                accts.append(Account(label=sid, session_id=sid,
                                     session_secret=secret))
            continue
        parts = re.split(r"[,:\s]+", line, maxsplit=1)
        if len(parts) == 2:
            number, pin = parts[0].strip(), parts[1].strip()
            accts.append(Account(label=number, number=number, pin=pin))
    return accts


def load_bulk_file(path: str) -> list[Account]:
    try:
        text = Path(path).read_text(encoding="utf-8")
    except OSError as e:
        log.error("[!] Cannot read bulk file %s: %s", path, e)
        return []
    return parse_bulk_lines(text.splitlines())


# ===========================================================================
# Interactive menu
# ===========================================================================

def _prompt(msg: str) -> str:
    try:
        return input(msg).strip()
    except (EOFError, KeyboardInterrupt):
        print()
        return ""


def interactive(cfg: Config) -> list[Account]:
    """Ask the user for single or bulk input; return accounts to process."""
    print("=" * 56)
    print("  REBTEL SCRAPER — interactive")
    print("=" * 56)
    print("  1) Single account   (number + PIN)")
    print("  2) Bulk from file   (number,pin per line)")
    print("  3) Bulk paste       (type several, blank line to end)")
    print("  4) Single session   (paste SinchAuthSession cookie)")
    choice = _prompt("Select [1-4]: ")

    if choice == "1" or choice == "":
        number = _prompt("Phone number (+27…): ")
        pin = getpass.getpass("4-digit PIN (hidden): ").strip()
        if number and pin:
            return [Account(label=number, number=number, pin=pin)]
        return []

    if choice == "2":
        path = _prompt("Path to accounts file: ")
        return load_bulk_file(path) if path else []

    if choice == "3":
        print("Enter one per line as  number,pin  — blank line to finish:")
        lines = []
        while True:
            ln = _prompt("> ")
            if not ln:
                break
            lines.append(ln)
        return parse_bulk_lines(lines)

    if choice == "4":
        val = _prompt("Paste SinchAuthSession value: ")
        c = Config(session_raw=val)
        sid, secret = c.resolve_session()
        if sid and secret:
            return [Account(label=sid, session_id=sid, session_secret=secret)]
        print("[!] Could not parse sessionId/secret from that value.")
        return []

    print("[!] Unknown choice.")
    return []


# ===========================================================================
# Main
# ===========================================================================

def build_parser():
    p = argparse.ArgumentParser(
        description="Scrape your own Rebtel account(s) via the signed API. "
                    "Run with no arguments for an interactive menu.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="Bulk file format (one per line):\n"
               "  +27XXXXXXXXX,1234\n"
               "  +27YYYYYYYYY:5678\n"
               "  session=<SinchAuthSession value>\n"
               "Lines starting with # are ignored.",
    )
    p.add_argument("--number", help="phone number for PIN login, e.g. +27XXXXXXXXX")
    p.add_argument("--pin", help="4-digit PIN (used with --number)")
    p.add_argument("--session", help="SinchAuthSession cookie value (JSON blob)")
    p.add_argument("--session-id", help="sessionId (if supplying parts separately)")
    p.add_argument("--secret", help="sessionSecret base64 (with --session-id)")
    p.add_argument("--bulk", metavar="FILE",
                   help="scrape many accounts from a file (number,pin per line)")
    p.add_argument("--output-dir", help="where to write the JSON dump(s)")
    p.add_argument("--discover", action="store_true",
                   help="also probe extra candidate endpoints")
    p.add_argument("--verbose", "-v", action="store_true")
    p.add_argument("--raw", action="store_true",
                   help="print the full raw Rebtel/Braintree response for each buy-path call")
    p.add_argument("--timeout", type=float, default=15.0)
    p.add_argument("--max-retries", type=int, default=4)
    p.add_argument("--concurrency", type=int, default=8)
    return p


def collect_accounts(cfg: Config, args: argparse.Namespace) -> list[Account]:
    """Decide what to scrape: CLI creds > --bulk file > interactive menu."""
    # explicit single credentials on the CLI / env / config
    sid, secret = cfg.resolve_session()
    if sid and secret:
        return [Account(label=sid, session_id=sid, session_secret=secret)]
    if cfg.number and cfg.pin:
        return [Account(label=cfg.number, number=cfg.number, pin=cfg.pin)]
    # bulk file
    if args.bulk:
        return load_bulk_file(args.bulk)
    # nothing supplied and we have a TTY → interactive
    if sys.stdin.isatty():
        return interactive(cfg)
    return []


def print_batch_summary(results: list[Result]):
    W = 72
    print("\n" + C.bold(C.cyan("═" * W)))
    print(C.bold("  BATCH SUMMARY") + C.dim("  (%d account%s)" % (
          len(results), "" if len(results) == 1 else "s")))
    print(C.bold(C.cyan("═" * W)))
    print(C.dim(f"  {'account':<22}{'status':<10}{'balance':<16}{'sections'}"))
    print(C.dim("  " + "─" * (W - 4)))
    for r in results:
        status = C.green("OK  ") if r.ok else C.red("FAIL")
        bal = f"{r.balance} {r.currency}".strip() if r.ok else C.dim(r.message[:28])
        secerr = f"{r.sections}/{r.errors}" if r.ok else "—"
        # pad on raw text, then colour, so columns line up
        print(f"  {r.account[:21]:<22}{status:<10}{bal[:15]:<16}{secerr}")
    ok = sum(1 for r in results if r.ok)
    tone = C.green if ok == len(results) else (C.yellow if ok else C.red)
    print(C.dim("  " + "─" * (W - 4)))
    print("  " + tone(C.bold(f"{ok}/{len(results)} succeeded")))
    print(C.bold(C.cyan("═" * W)))


# Rebtel World Credit top-ups — fixed denominations, productIds from the live account.
CREDIT_PRODUCTS = [
    {"productId": 1000, "amount": 5},
    {"productId": 1001, "amount": 10},
    {"productId": 1002, "amount": 25},
    {"productId": 1003, "amount": 50},
    {"productId": 1004, "amount": 100},
    {"productId": 1005, "amount": 150},
]


def _credit_to_product(cp, currency="USD") -> dict:
    amt = cp["amount"]
    return {"productId": cp["productId"], "name": "Rebtel Credits", "productType": "payg",
            "offeredAsSubscription": False, "minutes": 0, "discountDays": 0,
            "validForPeriod": 0, "categories": ["World Credit"],
            "productPrice": {"currencyId": currency, "amount": amt, "formatted": f"${amt}"}}


def choose_credit(currency="USD"):
    print("\n  " + C.bold("Credits") + C.dim("  — World Credit top-up"))
    for i, cp in enumerate(CREDIT_PRODUCTS, 1):
        print(f"   {i}) ${cp['amount']}")
    sel = _prompt(f"  amount [1-{len(CREDIT_PRODUCTS)}] (blank cancels): ")
    if sel.isdigit() and 1 <= int(sel) <= len(CREDIT_PRODUCTS):
        return _credit_to_product(CREDIT_PRODUCTS[int(sel) - 1], currency)
    return None


def buy_flow(api: "RebtelAPI"):
    print("\n  " + C.bold("Buy") + ":   1) Credits    2) Bundles")
    kind = _prompt("  choose [1-2]: ")
    if kind == "2":
        print("  " + C.yellow("Bundles — coming later."))
        return
    if kind != "1":
        print("  cancelled.")
        return
    prod = choose_credit()
    if not prod:
        print("  cancelled.")
        return
    preview_order(api, prod)                      # live quote + payload, no charge
    if _prompt("  proceed to payment? [y/N]: ").lower() != "y":
        print("  stopped at preview — nothing charged.")
        return
    name = _prompt("  cardholder name: ")
    email = _prompt("  billing email: ")
    address = prompt_address()
    if not address:
        print("  cancelled — billing country is required.")
        return
    card_meta = None
    nonce = _prompt("  paste a Braintree nonce, or ENTER to mint headless: ")
    if not nonce:
        card = prompt_card(name)
        if not card:
            print("  cancelled.")
            return
        nonce, card_meta = headless_nonce(api, card)
        if not nonce:
            return
    before = _fetch_calling(api)
    ok, order = place_order(api, prod, nonce, email, name, card_meta=card_meta, address=address)
    if ok:
        report_payment(order, before, _fetch_calling(api))


MANAGER_MENU = """  ===== REBTEL MANAGER =====
   1) Account snapshot
   2) Browse offers
   3) Buy  (credits / bundles)
   0) Quit"""


def manager_loop(cfg: Config, api: "RebtelAPI"):
    products: list = []
    while True:
        print("\n" + C.bold(C.cyan(MANAGER_MENU)))
        choice = _prompt("> ")
        if choice == "1":
            data = AccountData(scraped_at=datetime.now().isoformat(),
                               session_id=api.signer.session_id)
            scrape(api, cfg, data)
            summary(data)
            try:
                print(C.dim("  saved " + save(data, cfg.output_dir,
                                              label=cfg.number or "account")))
            except OSError:
                pass
        elif choice == "2":
            if not products:
                print("  " + C.dim("loading offers…"))
                products = get_products(api)
            if not products:
                print("  " + C.yellow("couldn't load offers (list endpoint unconfirmed)"))
                continue
            cc = _prompt("  country code (blank=all): ")
            cat = _prompt("  category (blank=all): ")
            print_products(filter_products(products, cc, cat))
        elif choice == "3":
            buy_flow(api)
        elif choice in ("0", "q", "quit", "exit"):
            print("later.")
            return
        else:
            print("  " + C.dim("pick a number."))


def run_manager(cfg: Config, acct: Account) -> int:
    """Log in once, then an interactive view / offers / buy loop (single account)."""
    http = Http(cfg)
    offset = sync_clock(http)
    sid, secret = acct.session_id.strip(), acct.session_secret.strip()
    if not (sid and secret):
        if not (acct.number and acct.pin):
            log.error("[!] no credentials"); return 2
        if not re.match(r"^\d{4}$", acct.pin):
            log.error("[!] PIN must be exactly 4 digits"); return 2
        log.info("Logging in as %s…", acct.number)
        try:
            sid, secret = login_with_pin(http, acct.number, acct.pin, offset)
        except LoginError as e:
            log.error("[!] login failed: %s", e); return 1
    try:
        signer = Signer(sid, secret)
    except ValueError as e:
        log.error("[!] bad session secret: %s", e); return 1
    api = RebtelAPI(http, signer, offset)
    print(C.green(f"[+] logged in — session {sid[:8]}…"))
    manager_loop(cfg, api)
    return 0


def main() -> int:
    global RAW
    args = build_parser().parse_args()
    RAW = bool(getattr(args, "raw", False))
    cfg = Config.load(args)
    logging.basicConfig(level=logging.DEBUG if cfg.verbose else logging.INFO,
                        format="%(message)s", stream=sys.stdout)
    logging.getLogger("urllib3").setLevel(logging.WARNING)
    logging.getLogger("requests").setLevel(logging.WARNING)

    accounts = collect_accounts(cfg, args)
    if not accounts:
        log.error("[!] No accounts to process.")
        log.error("    Single : --number +27XXXXXXXXX --pin 1234")
        log.error("    Bulk   : --bulk accounts.txt   (number,pin per line)")
        log.error("    Session: --session '<SinchAuthSession value>'")
        log.error("    …or just run with no arguments for the interactive menu.")
        return 2

    # Single account on a TTY → interactive manager (snapshot / offers / buy).
    # Bulk and non-interactive runs keep the scrape-and-save batch path.
    if len(accounts) == 1 and not args.bulk and sys.stdin.isatty():
        return run_manager(cfg, accounts[0])

    bulk = len(accounts) > 1
    results: list[Result] = []
    for i, acct in enumerate(accounts, 1):
        if bulk:
            print("\n" + "#" * 56)
            print(f"#  [{i}/{len(accounts)}]  {acct.display()}")
            print("#" * 56)
        data, res = process_account(cfg, acct)
        results.append(res)
        if data is not None:
            if bulk:
                # compact per-account line in bulk; full detail in the JSON
                print(f"  → {res.account}: {res.balance or 'N/A'} {res.currency} "
                      f"({res.sections} sections, {res.errors} warnings)")
                print(f"  → saved {res.path}")
            else:
                summary(data)
                print(f"\n[+] Saved: {res.path}")

    if bulk:
        print_batch_summary(results)

    return 0 if any(r.ok for r in results) else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        print("\n[!] Interrupted.")
        sys.exit(130)
