"""
Wishprise - single-file Flask backend (Vercel serverless friendly).

Routes
  GET  /                          -> index.html
  GET  /w/<id>                    -> index.html (the recipient opens a shared link)
  GET  /api/health                -> config check (?store=1 also test-writes and reads a file in Cloudinary)
  POST /api/sign-upload           -> signed Cloudinary upload parameters (no unsigned presets)
  POST /api/create                -> validate + store a wish, returns its random id
  GET  /api/wish/<id>             -> the stored wish (add ?k=<owner key> to include the reaction)
  POST /api/wish/<id>/reaction    -> the recipient attaches a recorded reaction

Design notes
  * Stateless: nothing is kept in memory between requests except a tiny best-effort rate limiter.
  * No database: each wish is one small JSON file stored in Cloudinary (see the Storage section).
  * Every text field is validated, length-capped, stripped of control / bidi-override characters and
    angle brackets. The frontend ALSO renders everything with textContent, so there are two layers.
  * Media URLs are accepted only if they point at THIS Cloudinary cloud, inside the wishprise/ folder.
"""
import base64
import hashlib
import hmac
import json
import os
import re
import secrets
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from datetime import date, datetime, timezone

from flask import Flask, jsonify, request, send_file
from werkzeug.exceptions import HTTPException

BASE_DIR = os.path.dirname(os.path.abspath(__file__))


# --------------------------------------------------------------------------------------
# Config (a local .env is read if present; real environment variables always win)
# --------------------------------------------------------------------------------------
def _load_dotenv(path):
    try:
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                key, _, val = line.partition("=")
                os.environ.setdefault(key.strip(), val.strip().strip("'\""))
    except OSError:
        pass


_load_dotenv(os.path.join(BASE_DIR, ".env"))


def _truthy(v):
    return str(v or "").strip().lower() in {"1", "true", "yes", "on"}


CLOUD_NAME = os.getenv("CLOUDINARY_CLOUD_NAME", "").strip()
CLOUD_KEY = os.getenv("CLOUDINARY_API_KEY", "").strip()
CLOUD_SECRET = os.getenv("CLOUDINARY_API_SECRET", "").strip()

MB = 1024 * 1024
MAX_PHOTOS, MAX_AUDIO, MAX_VIDEO = 15, 1, 1
BYTE_LIMITS = {"photo": 2 * MB, "bg": 2 * MB, "audio": 5 * MB, "video": 25 * MB, "reaction": 3 * MB}

# kind -> (Cloudinary resource_type, allowed formats). Cloudinary stores audio under "video".
UPLOAD_KINDS = {
    "photo": ("image", ("webp", "jpg", "jpeg", "png")),
    "bg": ("image", ("webp", "jpg", "jpeg", "png")),
    "audio": ("video", ("mp3", "m4a", "aac", "wav", "ogg", "opus", "flac", "webm", "mp4")),
    "video": ("video", ("mp4", "mov", "webm", "m4v", "3gp")),
    "reaction": ("video", ("webm", "mp4", "m4a", "ogg", "opus", "wav", "mp3")),
}

THEMES = {"aurora", "sunset", "ocean", "candy", "midnight", "cyber", "gold", "amethyst", "rose"}
LAYOUTS = {"orbit", "scrapbook", "garland"}
MAG_STYLES = {"retro", "fashion"}
LOCK_KEYS = ("party", "memories", "message")
PARAM_RANGES = {  # name: (min, max, default)
    "orbitRadius": (15, 40, 32), "orbitTilt": (10, 80, 55), "orbitSpeed": (1, 10, 4),
    "scrapOverlap": (0, 60, 30), "scrapRotation": (0, 25, 10),
    "garlandDip": (0, 80, 40), "garlandGravity": (0, 100, 50),
}
ID_RE = re.compile(r"^[A-Za-z0-9_-]{6,16}$")

app = Flask(__name__)
app.config["MAX_CONTENT_LENGTH"] = 64 * 1024          # JSON bodies only: 64 KB is plenty
app.json.ensure_ascii = False


class ValidationError(Exception):
    pass


def error(status, message):
    return jsonify(error=message), status


# --------------------------------------------------------------------------------------
# Sanitising + validation
# --------------------------------------------------------------------------------------
# control chars (keeps \t \n \r), zero-width space, LRM/RLM, bidi overrides/isolates, BOM.
# ZWJ/ZWNJ (U+200C/D) are KEPT on purpose: emoji sequences and Hindi/Gujarati need them.
_BAD_CHARS = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f​‎‏‪-‮⁠⁦-⁩﻿]")
_ANGLES = re.compile(r"[<>]")
_INLINE_WS = re.compile(r"[ \t ]+")
_MANY_NL = re.compile(r"\n{3,}")


def clean_text(value, max_len, *, multiline=False, required=False, field="field"):
    if value is None:
        value = ""
    if not isinstance(value, str):
        raise ValidationError(f"{field} must be text")
    s = unicodedata.normalize("NFC", value)
    s = _BAD_CHARS.sub("", s)
    s = _ANGLES.sub("", s)                                # no tags, ever
    s = s.replace("\r\n", "\n").replace("\r", "\n")
    if multiline:
        s = "\n".join(_INLINE_WS.sub(" ", line).strip() for line in s.split("\n"))
        s = _MANY_NL.sub("\n\n", s)
    else:
        s = _INLINE_WS.sub(" ", s.replace("\n", " "))
    s = s.strip()[:max_len].strip()
    if required and not s:
        raise ValidationError(f"{field} is required")
    return s


def clamp_int(value, lo, hi, default):
    if isinstance(value, bool):
        return default
    try:
        n = int(float(value))
    except (TypeError, ValueError):
        return default
    return max(lo, min(hi, n))


def valid_date(value):
    if value in (None, ""):
        return ""
    if not isinstance(value, str) or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", value):
        raise ValidationError("birthDate must look like YYYY-MM-DD")
    try:
        d = date.fromisoformat(value)
    except ValueError:
        raise ValidationError("birthDate is not a real date")
    if d > date.today() or d.year < 1900:
        raise ValidationError("birthDate is out of range")
    return value


def valid_time(value):
    if value in (None, ""):
        return ""
    if not isinstance(value, str) or not re.fullmatch(r"([01]\d|2[0-3]):[0-5]\d", value):
        raise ValidationError("birthTime must look like HH:MM")
    return value


def _media_url_re(kind):
    resource, formats = UPLOAD_KINDS[kind]
    return re.compile(
        rf"^https://res\.cloudinary\.com/{re.escape(CLOUD_NAME)}/{resource}/upload/(?:v\d{{1,12}}/)?"
        rf"wishprise/[A-Za-z0-9_-]{{6,48}}\.(?:{'|'.join(formats)})$"
    )


def valid_media_item(item, kind, field):
    if not CLOUD_NAME:
        raise ValidationError("Media uploads are not configured on this server")
    if not isinstance(item, dict):
        raise ValidationError(f"{field} is invalid")
    url = item.get("url")
    if not isinstance(url, str) or len(url) > 300 or not _media_url_re(kind).match(url):
        raise ValidationError(f"{field} must be an upload from this site")
    size = clamp_int(item.get("bytes"), 0, 10**9, -1)
    if size < 1 or size > BYTE_LIMITS[kind]:
        raise ValidationError(f"{field} is larger than the {BYTE_LIMITS[kind] // MB} MB limit")
    out = {"url": url, "bytes": size}
    if kind in ("photo", "bg"):
        out["w"] = clamp_int(item.get("w"), 1, 4000, 0) or None
        out["h"] = clamp_int(item.get("h"), 1, 4000, 0) or None
    return out


def validate_media(media):
    if media in (None, ""):
        media = {}
    if not isinstance(media, dict):
        raise ValidationError("media is invalid")
    photos = media.get("photos") or []
    if not isinstance(photos, list):
        raise ValidationError("photos is invalid")
    if len(photos) > MAX_PHOTOS:
        raise ValidationError(f"At most {MAX_PHOTOS} photos are allowed")
    out = {"photos": [valid_media_item(p, "photo", "photo") for p in photos]}
    for key, kind in (("audio", "audio"), ("video", "video"), ("bgImage", "bg")):
        out[key] = valid_media_item(media[key], kind, key) if media.get(key) else None
    return out


def validate_wish(body):
    """Whitelist-and-rebuild: only known fields survive, each cleaned and range-checked."""
    theme = body.get("theme")
    layout = body.get("layout")
    params_in = body.get("params") if isinstance(body.get("params"), dict) else {}
    locks_in = body.get("locks") if isinstance(body.get("locks"), dict) else {}
    mag_in = body.get("magazine") if isinstance(body.get("magazine"), dict) else {}

    coupons = body.get("coupons") or []
    if not isinstance(coupons, list):
        raise ValidationError("coupons is invalid")
    coupons = [c for c in (clean_text(c, 60, field="coupon") for c in coupons[:3]) if c]

    locks = {}
    for key in LOCK_KEYS:
        item = locks_in.get(key)
        if isinstance(item, dict):
            q = clean_text(item.get("question"), 120, field="question")
            a = clean_text(item.get("answer"), 60, field="answer")
            if q and a:
                locks[key] = {"question": q, "answer": a}

    return {
        "v": 1,
        "theme": theme if theme in THEMES else "aurora",
        "recipient": clean_text(body.get("recipient"), 40, required=True, field="recipient name"),
        "sender": clean_text(body.get("sender"), 40, field="sender name"),
        "birthDate": valid_date(body.get("birthDate")),
        "birthTime": valid_time(body.get("birthTime")),
        "letter": clean_text(body.get("letter"), 1200, multiline=True, field="letter"),
        "coupons": coupons,
        "layout": layout if layout in LAYOUTS else "scrapbook",
        "params": {k: clamp_int(params_in.get(k), lo, hi, dflt) for k, (lo, hi, dflt) in PARAM_RANGES.items()},
        "locks": locks,
        "bgDim": clamp_int(body.get("bgDim"), 0, 80, 45),
        "magazine": {
            "enabled": mag_in.get("enabled") is True,
            "style": mag_in.get("style") if mag_in.get("style") in MAG_STYLES else "retro",
            "title": clean_text(mag_in.get("title"), 60, field="magazine title"),
            "song": clean_text(mag_in.get("song"), 50, field="song"),
            "artist": clean_text(mag_in.get("artist"), 50, field="artist"),
        },
        "media": validate_media(body.get("media")),
    }


# --------------------------------------------------------------------------------------
# Storage: small JSON files kept in Cloudinary (no database)
#   wishprise/data/<id>.json  {"doc": <wish>, "owner_hash": <sha256>}   written once, never changed
#   wishprise/rx/<id>.json    the recipient's reaction (separate, so a recipient can never touch the wish)
# Writes are signed server-side with the API secret. Reads of the wish go through the public CDN
# (immutable, so caching is harmless); the reaction is read through the Admin API so we always get
# the newest version instead of a stale CDN copy.
# --------------------------------------------------------------------------------------
def doc_pid(wish_id):
    return f"wishprise/data/{wish_id}.json"


def rx_pid(wish_id):
    return f"wishprise/rx/{wish_id}.json"


def dump_doc(doc):
    return json.dumps(doc, ensure_ascii=False, separators=(",", ":"))


def _http_json(url, headers=None):
    """GET a JSON document. Returns None on 404; raises on any other failure."""
    req = urllib.request.Request(url, headers=headers or {})
    try:
        with urllib.request.urlopen(req, timeout=8) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            return None
        raise


def store_put(public_id, doc, *, overwrite):
    """Write a JSON file. With overwrite=False returns False if the id already exists."""
    params = {
        "public_id": public_id,
        "overwrite": "true" if overwrite else "false",
        "invalidate": "true",
        "timestamp": int(time.time()),
    }
    signature = cloudinary_signature(params)               # `file` and `api_key` are never signed
    uri = "data:application/json;base64," + base64.b64encode(dump_doc(doc).encode("utf-8")).decode()
    form = dict(params, file=uri, api_key=CLOUD_KEY, signature=signature)
    req = urllib.request.Request(
        f"https://api.cloudinary.com/v1_1/{CLOUD_NAME}/raw/upload",
        data=urllib.parse.urlencode(form).encode("utf-8"), method="POST")
    with urllib.request.urlopen(req, timeout=10) as resp:
        result = json.loads(resp.read().decode("utf-8"))
    return not result.get("existing")


def store_get(public_id):
    """Read through the CDN (fine for files that are never rewritten)."""
    return _http_json(f"https://res.cloudinary.com/{CLOUD_NAME}/raw/upload/{public_id}")


def store_get_latest(public_id):
    """Read the newest version of a file that may be rewritten (asks the Admin API for its versioned URL)."""
    try:
        token = base64.b64encode(f"{CLOUD_KEY}:{CLOUD_SECRET}".encode()).decode()
        info = _http_json(f"https://api.cloudinary.com/v1_1/{CLOUD_NAME}/resources/raw/upload/{public_id}",
                          {"Authorization": f"Basic {token}"})
        if info is None:
            return None
        return _http_json(info["secure_url"])
    except urllib.error.HTTPError:                          # Admin API limit or hiccup: fall back to the CDN copy
        return store_get(public_id)


def fetch_wish(wish_id):
    rec = store_get(doc_pid(wish_id))
    if not isinstance(rec, dict) or "doc" not in rec:
        return None, None
    return rec["doc"], rec.get("owner_hash", "")


# --------------------------------------------------------------------------------------
# Tiny best-effort rate limiter (per serverless instance; just keeps casual abuse down)
# --------------------------------------------------------------------------------------
_hits = {}


def rate_limited(bucket, limit, window):
    ip = (request.headers.get("x-forwarded-for", "").split(",")[0].strip() or request.remote_addr or "?")
    now = time.time()
    key = (bucket, ip)
    recent = [t for t in _hits.get(key, []) if now - t < window]
    if len(recent) >= limit:
        _hits[key] = recent
        return True
    recent.append(now)
    _hits[key] = recent
    if len(_hits) > 5000:
        for k in [k for k, v in _hits.items() if not v or now - v[-1] > window]:
            _hits.pop(k, None)
    return False


# --------------------------------------------------------------------------------------
# Cloudinary signed uploads (SHA-1 over the sorted params + API secret, per Cloudinary's spec)
# --------------------------------------------------------------------------------------
def cloudinary_ready():
    return bool(CLOUD_NAME and CLOUD_KEY and CLOUD_SECRET)


def cloudinary_signature(params):
    to_sign = "&".join(f"{k}={params[k]}" for k in sorted(params) if params[k] not in (None, ""))
    return hashlib.sha1((to_sign + CLOUD_SECRET).encode("utf-8")).hexdigest()


def sign_one(kind):
    resource, formats = UPLOAD_KINDS[kind]
    prefix = "r_" if kind == "reaction" else ""
    params = {
        "allowed_formats": ",".join(formats),          # server decides what may be uploaded
        "public_id": f"wishprise/{prefix}{secrets.token_urlsafe(12)}",   # random, so URLs can't be guessed
        "tags": "wishprise",
        "timestamp": int(time.time()),
    }
    return {
        "kind": kind,
        "resource_type": resource,
        "upload_url": f"https://api.cloudinary.com/v1_1/{CLOUD_NAME}/{resource}/upload",
        "params": params,
        "signature": cloudinary_signature(params),
    }


def _count(body, key, maximum):
    v = body.get(key, 0)
    if v is True:
        v = 1
    if v is False or v is None:
        v = 0
    if not isinstance(v, int) or v < 0:
        raise ValidationError(f"{key} must be a whole number")
    if v > maximum:
        raise ValidationError(f"At most {maximum} {key} per wish")
    return v


# --------------------------------------------------------------------------------------
# Routes
# --------------------------------------------------------------------------------------
@app.get("/")
@app.get("/w/<wish_id>")
def index(wish_id=None):
    resp = send_file(os.path.join(BASE_DIR, "index.html"), mimetype="text/html", max_age=0)
    resp.headers["Cache-Control"] = "no-cache"
    return resp


@app.get("/api/health")
def health():
    info = {"ok": True, "cloudinary": cloudinary_ready()}
    if request.args.get("store") == "1" or request.args.get("db") == "1":
        try:
            store_put("wishprise/data/healthcheck.json", {"ok": True, "t": int(time.time())}, overwrite=True)
            info["store"] = store_get_latest("wishprise/data/healthcheck.json") is not None
        except Exception as exc:                          # report, never leak details
            app.logger.warning("health store check failed: %s", type(exc).__name__)
            info["store"] = False
    return jsonify(info)


@app.post("/api/sign-upload")
def sign_upload():
    if not cloudinary_ready():
        return error(503, "Uploads are not configured on this server")
    if rate_limited("sign", 20, 600):
        return error(429, "Too many requests, please wait a few minutes")
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return error(400, "Send a JSON object")

    try:
        if body.get("wish_id") is not None:                              # a recipient attaching a reaction
            wish_id = body.get("wish_id")
            if not isinstance(wish_id, str) or not ID_RE.match(wish_id):
                raise ValidationError("Unknown surprise")
            doc, _ = fetch_wish(wish_id)
            if doc is None:
                return error(404, "Surprise not found")
            plan = ["reaction"]
        else:
            plan = (["photo"] * _count(body, "images", MAX_PHOTOS)
                    + ["audio"] * _count(body, "audio", MAX_AUDIO)
                    + ["video"] * _count(body, "video", MAX_VIDEO)
                    + ["bg"] * _count(body, "bg", 1))
            if not plan:
                raise ValidationError("Nothing to upload")
    except ValidationError as exc:
        return error(400, str(exc))

    return jsonify(cloud_name=CLOUD_NAME, api_key=CLOUD_KEY, uploads=[sign_one(k) for k in plan])


@app.post("/api/create")
def create():
    if rate_limited("create", 8, 600):
        return error(429, "Too many surprises created just now, please wait a few minutes")
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return error(400, "Send a JSON object")
    try:
        wish = validate_wish(body)
    except ValidationError as exc:
        return error(400, str(exc))

    owner_key = secrets.token_urlsafe(16)
    owner_hash = hashlib.sha256(owner_key.encode()).hexdigest()
    for _ in range(5):
        wish_id = secrets.token_urlsafe(6)                # 48 random bits, not guessable
        if store_put(doc_pid(wish_id), {"doc": wish, "owner_hash": owner_hash}, overwrite=False):
            return jsonify(id=wish_id, owner_key=owner_key), 201
        # id already taken: draw another
    return error(500, "Could not create the surprise, please try again")


@app.get("/api/wish/<wish_id>")
def get_wish(wish_id):
    if not ID_RE.match(wish_id):
        return error(404, "Surprise not found")
    doc, owner_hash = fetch_wish(wish_id)
    if doc is None:
        return error(404, "Surprise not found")
    key = request.args.get("k", "")
    is_owner = bool(key) and hmac.compare_digest(hashlib.sha256(key.encode()).hexdigest(), owner_hash)
    doc.pop("reaction", None)
    if is_owner:                                          # only the creator may hear the reaction
        reaction = store_get_latest(rx_pid(wish_id))
        if isinstance(reaction, dict):
            doc["reaction"] = reaction
    resp = jsonify(id=wish_id, owner=is_owner, payload=doc)
    resp.headers["Cache-Control"] = "private, no-store"
    return resp


@app.post("/api/wish/<wish_id>/reaction")
def add_reaction(wish_id):
    if not ID_RE.match(wish_id):
        return error(404, "Surprise not found")
    if rate_limited("reaction", 10, 600):
        return error(429, "Too many requests, please wait a few minutes")
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return error(400, "Send a JSON object")
    try:
        item = valid_media_item(body, "reaction", "reaction")
    except ValidationError as exc:
        return error(400, str(exc))
    item["seconds"] = clamp_int(body.get("seconds"), 0, 40, 0)
    item["at"] = datetime.now(timezone.utc).isoformat(timespec="seconds")

    doc, _ = fetch_wish(wish_id)
    if doc is None:
        return error(404, "Surprise not found")
    store_put(rx_pid(wish_id), item, overwrite=True)
    return jsonify(ok=True)


# --------------------------------------------------------------------------------------
# Errors + security headers
# --------------------------------------------------------------------------------------
@app.errorhandler(Exception)
def on_error(exc):
    wants_json = request.path.startswith("/api/")
    if isinstance(exc, HTTPException):
        return (error(exc.code, "Request too large" if exc.code == 413 else exc.name) if wants_json else exc)
    app.logger.exception("Unhandled error")
    return error(500, "Something went wrong on our side") if wants_json else ("Server error", 500)


CSP = "; ".join([
    "default-src 'self'",
    "script-src 'self' 'unsafe-inline' https://cdn.jsdelivr.net https://cdnjs.cloudflare.com",  # index.html is one file with inline JS
    "style-src 'self' 'unsafe-inline' https://fonts.googleapis.com",
    "font-src https://fonts.gstatic.com",
    "img-src 'self' data: blob: https://res.cloudinary.com",
    "media-src 'self' blob: https://res.cloudinary.com",
    "connect-src 'self' blob: data: https://api.cloudinary.com https://res.cloudinary.com",
    "object-src 'none'", "base-uri 'none'", "form-action 'self'", "frame-ancestors 'none'",
])


@app.after_request
def secure(resp):
    resp.headers.setdefault("X-Content-Type-Options", "nosniff")
    resp.headers.setdefault("Referrer-Policy", "same-origin")
    resp.headers.setdefault("Permissions-Policy", "camera=(), geolocation=(), microphone=(self)")
    if resp.mimetype == "text/html":
        resp.headers["Content-Security-Policy"] = CSP
    return resp


if __name__ == "__main__":                                 # local dev: python app.py
    app.run(host="127.0.0.1", port=int(os.getenv("PORT", "5000")), debug=True)
