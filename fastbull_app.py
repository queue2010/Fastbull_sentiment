import os
import datetime
import time
import threading
import re
import json
import sys
import uuid
import signal
import subprocess
from flask import Flask, jsonify, render_template_string
from pymongo import MongoClient, ReturnDocument
from pymongo.errors import DuplicateKeyError
from zoneinfo import ZoneInfo
from playwright.sync_api import sync_playwright

app = Flask(__name__)

# --- ENVIRONMENT VARIABLES & SECRETS ---
MONGO_URI = os.environ.get('MONGO_URI', 'mongodb://localhost:27017/')

# --- MONGO DATABASE CONFIGURATION ---
# Short timeouts so a slow/unreachable DB can never freeze the scheduler thread.
client = MongoClient(
    MONGO_URI,
    serverSelectionTimeoutMS=10000,
    connectTimeoutMS=10000,
    socketTimeoutMS=20000,
)
# Fresh database for the XM data source: nothing recorded from the previous FastBull aggregate page
# (id=-1) can leak into the XM baselines/charts. Override with the MONGO_DB_NAME environment variable if needed.
db = client[os.environ.get("MONGO_DB_NAME", "xm_sentiment_db")]

baseline_collection = db["session_baselines"]
daily_baseline_collection = db["daily_baselines"]
cache_collection = db["api_cache"]
chart_history_collection = db["session_chart_history"]
lock_collection = db["scheduler_lock"]

# Single source of truth for where every data point (live data AND baselines) comes from.
SOURCE_URL = "https://fxssi.com/tools/current-ratio?filter=xm"
# The FXSSI page also carries illustrative / historical percentages (e.g. in its sentiment-signal illustration).
# Only the page's own live data call is used. Reading the visible page text is a last resort that cannot tell
# live numbers from illustrations, so it is OFF unless ENABLE_DOM_FALLBACK=1 is set.
ENABLE_DOM_FALLBACK = os.environ.get("ENABLE_DOM_FALLBACK", "").strip() == "1"
USD_PAIRS = ("EURUSD", "GBPUSD", "AUDUSD", "NZDUSD", "USDCAD", "USDCHF", "USDJPY")

# --- SCRAPE SCHEDULING CONFIG ---
WORKER_MODE = "--scrape-worker" in sys.argv   # child process that only runs the browser scrape
RESULT_MARKER = "__SCRAPE_RESULT__:"
SLOT_MINUTE_OFFSET = 1        # scrape at :01, :11, :21, :31, :41, :51
SCRAPE_TIMEOUT_SEC = 80       # hard kill limit for one browser scrape
WORKER_DEADLINE_SEC = 60      # the browser worker stops polling by itself after this
MAX_ATTEMPTS_PER_SLOT = 3     # retries inside a slot if FastBull returns nothing
RETRY_DELAY_SEC = 5
LEASE_TTL_SEC = 400           # cross-process lock; auto-expires if a holder dies
HOLDER_ID = f"{os.getpid()}-{uuid.uuid4().hex[:8]}"
scrape_mutex = threading.Lock()

# In-memory diagnostics, exposed at /health so a failing scrape explains itself.
scrape_status = {
    "last_attempt_utc": None,
    "last_outcome": "no attempt yet",
    "last_success_utc": None,
    "last_worker_returncode": None,
    "last_worker_output_tail": [],
    "scheduler_loop_heartbeat_utc": None,
}

def set_status(**kw):
    scrape_status.update(kw)

# --- FULL 28-PAIR MATRIX + GOLD SYMBOL LIST ---
FASTBULL_SYMBOLS = [
    # Majors (7)
    "EURUSD", "GBPUSD", "AUDUSD", "NZDUSD", "USDCHF", "USDCAD", "USDJPY",
    # Crosses (21)
    "EURGBP", "EURAUD", "EURNZD", "EURCAD", "EURCHF", "EURJPY",
    "GBPAUD", "GBPNZD", "GBPCAD", "GBPCHF", "GBPJPY",
    "AUDCAD", "AUDCHF", "AUDJPY", "AUDNZD",
    "NZDCAD", "NZDCHF", "NZDJPY",
    "CADCHF", "CADJPY",
    "CHFJPY",
    # Gold
    "XAUUSD"
]

def clean_symbol_key(key_str):
    """Strips all non-alphanumeric characters (slashes, brackets, hyphens) and lowercases."""
    return re.sub(r'[^a-zA-Z0-9]', '', str(key_str)).lower()

def get_safe_volume(data_dict, primary_key, secondary_key, fallback_value):
    val = data_dict.get(primary_key)
    if val is None:
        val = data_dict.get(secondary_key)
    return float(val) if val is not None else float(fallback_value)

def get_ny_time():
    return datetime.datetime.now(ZoneInfo("America/New_York"))

def load_db_document(collection, doc_id="state_doc"):
    try:
        doc = collection.find_one({"_id": doc_id})
        return doc if doc else {}
    except Exception:
        return {}

def save_db_document(collection, data, doc_id="state_doc"):
    try:
        data["_id"] = doc_id
        collection.replace_one({"_id": doc_id}, data, upsert=True)
    except Exception as e:
        print(f"Database Write Error: {str(e)}")

def get_current_session_details(ny_dt):
    hour = ny_dt.hour
    if 3 <= hour < 8:
        return "LONDON", 3
    elif 8 <= hour < 18:
        return "NEW YORK", 8
    else:
        return "ASIA", 18

def parse_sentiment_text(text):
    """
    Parses text looking for symbol names and percentage values across expanded DOM containers.
    """
    results = {}
    for sym in FASTBULL_SYMBOLS:
        std_key = sym.upper()
        clean_key = clean_symbol_key(sym)
        if len(clean_key) == 6:
            pair_regex = rf"(?:\[)?{clean_key[:3]}[/\\-]?{clean_key[3:]}(?:\])?"
        else:
            pair_regex = clean_key
            
        pattern = rf'{pair_regex}[\s\S]{{0,250}}?(\d+(?:\.\d+)?)%'
        match = re.search(pattern, text, re.IGNORECASE)
        if match:
            long_pct = float(match.group(1))
            results[std_key] = {"long": long_pct, "short": round(100.0 - long_pct, 1)}
    return results

BLOCKED_URL_PARTS = (
    "fx-sentiment-signal",   # FXSSI illustration image: never loaded, never read
    "doubleclick", "googlesyndication", "google-analytics", "googletagmanager", "googleadservices",
    "adservice", "facebook.net", "facebook.com/tr", "hotjar", "clarity.ms", "taboola", "outbrain",
    "criteo", "adsystem", "amazon-adsystem", "scorecardresearch", "rumt-us.com",
)

SENSITIVE_HEADER_HINTS = ("cookie", "authorization", "token")

def _num(v):
    if isinstance(v, bool):
        return None
    if isinstance(v, (int, float)):
        return float(v)
    if isinstance(v, str):
        try:
            return float(v.strip().rstrip("%"))
        except ValueError:
            return None
    return None

def _to_int(v):
    if isinstance(v, bool):
        return None
    try:
        return int(v)
    except (TypeError, ValueError):
        return None

def expand_nested_json(node, depth=0):
    """FastBull wraps its payload as a JSON *string* (field 'bodyMessage'); decode such strings recursively."""
    if depth > 5:
        return node
    if isinstance(node, str):
        if len(node) > 1 and node[0] in "{[" and len(node) < 3000000:
            try:
                return expand_nested_json(json.loads(node), depth + 1)
            except ValueError:
                return node
        return node
    if isinstance(node, list):
        return [expand_nested_json(x, depth) for x in node]
    if isinstance(node, dict):
        return {k: expand_nested_json(v, depth) for k, v in node.items()}
    return node

def describe_structure(root, broker_id):
    """A few short lines describing the payload layout (two levels deep), so an unexpected format
    can be diagnosed from /health."""
    lines = []

    def describe(node, label, depth):
        if not isinstance(node, dict):
            return
        lines.append(f"{label} keys: " + ", ".join(str(k) for k in list(node.keys())[:14]))
        for k, v in list(node.items())[:10]:
            if isinstance(v, list):
                first = json.dumps(v[0])[:150] if v else None
                lines.append(f"{label}.{k}: list[{len(v)}] first={first}")
            elif isinstance(v, dict) and depth < 2:
                describe(v, f"{label}.{k}", depth + 1)

    describe(root, "root", 1)

    def find(n):
        if isinstance(n, dict):
            if _to_int(n.get("brokerId")) == broker_id and any(
                    (not isinstance(v, (dict, list))) and _num(v) is not None and k.lower() != "brokerid"
                    for k, v in n.items()):
                return n
            for v in n.values():
                r = find(v)
                if r is not None:
                    return r
        elif isinstance(n, list):
            for v in n:
                r = find(v)
                if r is not None:
                    return r
        return None

    sample = find(root)
    lines.append("broker sample: " + (json.dumps(sample)[:220] if sample else "none found"))
    return [l[:225] for l in lines]

def _long_pct_from_fields(d):
    """Long % from an object's own fields. Returns (long_pct, explicit): explicit=True when both a long and a
    short field were present and add up to ~100 (or ~1)."""
    longs, shorts = [], []
    for k, v in d.items():
        if isinstance(v, (list, dict)):
            continue
        x = _num(v)
        if x is None:
            continue
        kl = k.lower()
        if any(h in kl for h in ("long", "buy", "bull")):
            longs.append(x)
        elif any(h in kl for h in ("short", "sell", "bear")):
            shorts.append(x)
    for lv in longs:
        for sv in shorts:
            total = lv + sv
            if abs(total - 1.0) < 0.02:
                lv, sv, total = lv * 100, sv * 100, total * 100
            if abs(total - 100.0) <= 1.5 and 0 <= lv <= 100:
                return lv, True
    if longs and not shorts and 1.0 < longs[0] <= 100:
        return longs[0], False
    return None, False

def extract_ratio_map(root, info=None):
    """
    Generic reader for FXSSI-style payloads. Understands: {PAIR: {long, short}}, {PAIR: number},
    {PAIR: {..., 'xm': number}} and lists of objects that name their pair.
    BROKER SAFETY: the payload may hold several brokers (XM, Average, ...). Values found under a key/field that
    names XM are preferred; if nothing is tagged XM and the values come from more than one place, the reading is
    refused ("ambiguous") instead of guessing. Returns ({SYMBOL: long_pct}, assumed); `info` (a dict) is filled
    with how the values were chosen: mode, path and a sample.
    """
    import re as _re
    records = []   # (symbol, long_pct, explicit, path, xm_tagged, raw)
    known = {clean_symbol_key(k): k.upper() for k in FASTBULL_SYMBOLS}

    def resolve(name):
        return known.get(clean_symbol_key(name)) if isinstance(name, str) else None

    def is_xm(text):
        return bool(_re.search(r"(^|[^a-z])xm($|[^a-z])", str(text).lower()))

    def walk(n, path):
        if isinstance(n, list):
            for x in n:
                walk(x, path)
        elif isinstance(n, dict):
            for k, v in n.items():
                sym = resolve(k)
                if not sym:
                    continue
                if isinstance(v, dict):
                    lp, explicit = _long_pct_from_fields(v)
                    tagged = False
                    if lp is None:
                        for kk, vv in v.items():
                            x = _num(vv) if not isinstance(vv, (dict, list)) else None
                            if x is not None and is_xm(kk) and 0 <= x <= 100:
                                lp, explicit, tagged = x, False, True
                                break
                    if lp is not None:
                        records.append((sym, lp, explicit, path, tagged, v))
                elif isinstance(v, (list, tuple)):
                    nums = [_num(x) for x in v] if len(v) == 2 else []
                    if len(nums) == 2 and None not in nums:
                        lv, sv = nums
                        tot = lv + sv
                        if abs(tot - 1.0) < 0.02:
                            lv, tot = lv * 100, tot * 100
                        if abs(tot - 100.0) <= 1.5 and 0 <= lv <= 100:
                            records.append((sym, lv, False, path, False, v))
                else:
                    x = _num(v)
                    if x is not None and 0 <= x <= 100:
                        records.append((sym, x, False, path, False, v))
            for k, v in n.items():
                if isinstance(v, str):
                    sym = resolve(v)
                    if sym:
                        lp, explicit = _long_pct_from_fields(n)
                        if lp is not None:
                            tagged = any(is_xm(x) for x in n.values() if isinstance(x, str) and x is not v)
                            records.append((sym, lp, explicit, path, tagged, n))
            for k, v in n.items():
                if isinstance(v, (dict, list)):
                    walk(v, path + (str(k),))

    walk(root, ())

    structural = [r for r in records if any(is_xm(p) for p in r[3])]      # e.g. brokers/xm/<pairs>
    tagged = [r for r in records if r[4]]                                  # e.g. pairs/<pair>/{..., "xm": n}
    if structural:
        pool, mode = structural, "xm-broker-table"
    elif tagged:
        pool, mode = tagged, "xm-tagged"
    else:
        pool, mode = records, "single-group"

    # The page's data also carries stray example/historical entries (e.g. its sentiment-signal illustration).
    # The real table is the place holding by far the most pairs; entries from anywhere else are ignored.
    by_path = {}
    for r in pool:
        by_path.setdefault(r[3], set()).add(r[0])
    chosen = pool
    if len(by_path) > 1:
        ranked = sorted(by_path.items(), key=lambda kv: len(kv[1]), reverse=True)
        top_path, top_syms = ranked[0]
        second = len(ranked[1][1])
        if len(top_syms) >= 7 and len(top_syms) >= 3 * second:
            chosen = [r for r in pool if r[3] == top_path]
            mode += f" (main table: {len(top_syms)} pairs)"
        else:
            labels = ["/".join(g) or "(root)" for g, _ in ranked[:4]]
            chosen, mode = [], f"ambiguous: {len(by_path)} places hold pairs, none clearly the main table: {labels}"

    ignored = [r for r in records if not any(r is c for c in chosen)] if chosen else []
    out, assumed, samples = {}, False, {}
    for sym, lp, explicit, path, tagged, raw in chosen:
        out[sym] = lp
        assumed = assumed or not explicit
        if sym in ("EURUSD", "USDJPY"):
            samples[sym] = ("/".join(path) or "(root)", json.dumps(raw)[:140])
    # lone unlabelled numbers that are tiny look like prices / fractions, not percentages
    if assumed and out:
        vals = sorted(out.values())
        if vals[len(vals) // 2] < 5:
            out, mode = {}, "rejected: values look like prices"
    if info is not None:
        info.update({
            "mode": mode,
            "samples": samples,
            "ignored": ([f"{r[0]}={r[1]} from [{'/'.join(r[3]) or '(root)'}]" for r in ignored[:5]]
                        + ([f"... {len(ignored)} in total"] if len(ignored) > 5 else []))
        })
    return out, assumed

def leaf_samples(root):
    """Short samples of the XM broker table and of the per-pair view, for diagnosing an unexpected layout."""
    import re as _re
    lines = []

    def is_xm(t):
        return bool(_re.search(r"(^|[^a-z])xm($|[^a-z])", str(t).lower()))

    def show(label, node):
        if isinstance(node, dict):
            items = list(node.items())[:2]
            lines.append(f"{label}: " + json.dumps(dict(items))[:200])
        else:
            lines.append(f"{label}: " + json.dumps(node)[:200])

    if isinstance(root, dict):
        brokers = root.get("brokers")
        if isinstance(brokers, dict):
            for k, v in brokers.items():
                if is_xm(k):
                    show("leaf brokers/" + str(k) + " (first 2)", v)
                    if isinstance(v, dict):
                        lines.append("leaf brokers/xm has pairs: " + ", ".join(str(x) for x in list(v.keys())[:30]))
        pairs = root.get("pairs")
        if isinstance(pairs, dict):
            show("leaf pairs (first 2)", pairs)
    return [l[:225] for l in lines]

def fetch_fxssi_sentiment():
    """
    Main data source: FXSSI current ratio for the XM broker (runs inside the --scrape-worker process).
    Reads the page's own JSON calls first, the page text as a last resort. Every step is logged with elapsed
    time, and an unexpected layout is described, so it can be diagnosed from /health.
    Returns {"symbols": {SYMBOL: {"long","short"}}, "assumed": bool, "via": "api"|"dom"} or None.
    """
    t0 = time.time()
    deadline = t0 + WORKER_DEADLINE_SEC
    collected, flags, seen_urls = {}, {"assumed": False, "via": "api"}, []
    logged_struct = {"n": 0}

    def wlog(msg):
        print(f"[{time.time() - t0:5.1f}s] {msg}", flush=True)

    def handle_response(response):
        try:
            req = response.request
            ctype = (response.headers.get("content-type", "") or "").lower()
            if req.resource_type not in ("xhr", "fetch") or "json" not in ctype or response.status != 200:
                return
            body = response.text()
            if len(body) > 3000000:
                return
            data = expand_nested_json(json.loads(body))
            info = {}
            found, assumed = extract_ratio_map(data, info)
            if len(seen_urls) < 6:
                seen_urls.append(response.url[:150])
                wlog(f"JSON call: {response.url[:170]} -> {len(found)} pairs (assumed={assumed}); read mode: {info.get('mode')}")
                for sym_, (spath_, sraw_) in (info.get("samples") or {}).items():
                    wlog(f"{sym_} read from [{spath_}]: {sraw_}")
                if info.get("ignored"):
                    wlog(f"ignored readings (not part of the main table): {info['ignored']}")
            if found:
                collected.update(found)
                flags["assumed"] = flags["assumed"] or assumed
                flags["mode"] = info.get("mode")
            if not all(p_ in collected for p_ in USD_PAIRS) and logged_struct["n"] < 3:
                logged_struct["n"] += 1
                for line in leaf_samples(data):
                    wlog(line)
            elif logged_struct["n"] < 2:
                logged_struct["n"] += 1
                for line in describe_structure(data, -999)[:7]:
                    wlog(f"JSON structure: {line}")
        except Exception as e:
            wlog(f"handler error: {str(e).splitlines()[0][:100]}")

    def route_handler(route):
        """Skip images/media/fonts and ad/analytics hosts: far less memory and load time."""
        try:
            req = route.request
            u = req.url.lower()
            if req.resource_type in ("image", "media", "font") or any(b in u for b in BLOCKED_URL_PARTS):
                route.abort()
            else:
                route.continue_()
        except Exception:
            pass

    def as_result():
        syms = {k: {"long": round(v, 1), "short": round(100.0 - v, 1)} for k, v in collected.items()}
        return {"symbols": syms, "assumed": flags["assumed"], "via": flags["via"], "mode": flags.get("mode")}

    try:
        with sync_playwright() as p:
            wlog("playwright started")
            browser = p.chromium.launch(
                headless=True,
                args=["--no-sandbox", "--disable-dev-shm-usage", "--disable-gpu", "--no-zygote",
                      "--disable-extensions", "--disable-background-networking", "--mute-audio"])
            wlog(f"browser launched (page-text fallback: {'ON' if ENABLE_DOM_FALLBACK else 'off'}; data taken from the live data call only)")
            try:
                page = browser.new_page(
                    user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36")
                page.set_default_timeout(20000)
                page.route("**/*", route_handler)
                page.on("response", handle_response)
                try:
                    resp = page.goto(SOURCE_URL, wait_until="domcontentloaded", timeout=25000)
                    wlog(f"page loaded, status={resp.status if resp else None}")
                except Exception as nav_err:
                    wlog(f"navigation warning: {str(nav_err).splitlines()[0][:140]}")

                while time.time() < deadline:
                    page.wait_for_timeout(1000)
                    if all(p_ in collected for p_ in USD_PAIRS):
                        wlog(f"success via API: {len(collected)} pairs (orientation assumed={flags['assumed']})")
                        return as_result()
                    if ENABLE_DOM_FALLBACK and time.time() - t0 > 15:
                        try:
                            text = page.inner_text("body", timeout=3000)
                            dom = parse_sentiment_text(text)
                            if dom:
                                flags["via"], flags["assumed"] = "dom", True
                                for k, v in dom.items():
                                    collected.setdefault(k, float(v["long"]))
                                if all(p_ in collected for p_ in USD_PAIRS):
                                    wlog(f"success via page text: {len(collected)} pairs (orientation assumed)")
                                    return as_result()
                        except Exception as e:
                            if not flags.get("dom_logged"):
                                flags["dom_logged"] = True
                                wlog(f"page text not readable yet (logged once): {str(e).splitlines()[0][:80]}")
                wlog(f"deadline reached with {len(collected)} pairs; JSON calls seen: {seen_urls}")
                return None
            finally:
                browser.close()
    except Exception as e:
        wlog(f"Playwright exception: {str(e)[:250]}")
        return None

def record_chart_snapshot(symbols, current_session_label, current_date_str, ny_now):
    """Computes combined session + daily deltas for trend charting.
    USD pairs only: each currency uses its own USD pair (reversed where USD is the base);
    USD is the average of the 7 USD pairs."""
    try:
        stored_baseline = load_db_document(baseline_collection)
        baseline_volumes = stored_baseline.get("volumes", {})
        stored_daily_baseline = load_db_document(daily_baseline_collection, "daily_state_doc")
        daily_baseline_volumes = stored_daily_baseline.get("volumes", {})

        majors = ["EUR", "GBP", "USD", "AUD", "NZD", "CAD", "CHF", "JPY"]
        tracked_assets = majors + ["GOLD"]

        sess_long_delta = {a: 0.0 for a in tracked_assets}
        sess_short_delta = {a: 0.0 for a in tracked_assets}
        daily_long_delta = {a: 0.0 for a in tracked_assets}
        daily_short_delta = {a: 0.0 for a in tracked_assets}
        usd_pairs = 0

        for name, live in symbols.items():
            cleaned_name = clean_symbol_key(name)
            l_long, l_short = float(live.get("long", 0)), float(live.get("short", 0))

            b_val = baseline_volumes.get(name, {})
            d_val = daily_baseline_volumes.get(name, {})
            b_long = get_safe_volume(b_val, "long", "longVolume", l_long)
            b_short = get_safe_volume(b_val, "short", "shortVolume", l_short)
            d_long = get_safe_volume(d_val, "longVolume", "long", l_long)
            d_short = get_safe_volume(d_val, "shortVolume", "short", l_short)

            if cleaned_name == "xauusd":
                sess_long_delta["GOLD"] = (l_long - b_long)
                sess_short_delta["GOLD"] = (l_short - b_short)
                daily_long_delta["GOLD"] = (l_long - d_long)
                daily_short_delta["GOLD"] = (l_short - d_short)
                continue

            if len(cleaned_name) != 6: continue
            base, quote = cleaned_name[0:3].upper(), cleaned_name[3:6].upper()
            if base in majors and quote in majors and "USD" in (base, quote):
                usd_pairs += 1
                sess_long_delta[base] += (l_long - b_long); sess_short_delta[base] += (l_short - b_short)
                sess_long_delta[quote] += (l_short - b_short); sess_short_delta[quote] += (l_long - b_long)
                daily_long_delta[base] += (l_long - d_long); daily_short_delta[base] += (l_short - d_short)
                daily_long_delta[quote] += (l_short - d_short); daily_short_delta[quote] += (l_long - d_long)

        # USD is the AVERAGE over its pairs, so it is on the same scale as the single-pair currencies
        if usd_pairs > 0:
            for d in (sess_long_delta, sess_short_delta, daily_long_delta, daily_short_delta):
                d["USD"] /= usd_pairs

        stored_chart = load_db_document(chart_history_collection, "chart_state_doc")
        same_chart = (stored_chart.get("session") == current_session_label and
                      stored_chart.get("source_url") == SOURCE_URL)
        points = stored_chart.get("points", {}) if same_chart else {}

        timestamp = ny_now.strftime("%H:%M:%S")
        for cur in tracked_assets:
            net_shift = round(sess_long_delta[cur] - sess_short_delta[cur], 2)
            d_net_shift = round(daily_long_delta[cur] - daily_short_delta[cur], 2)
            combined_value = round(net_shift + d_net_shift, 2)
            points.setdefault(cur, []).append({"t": timestamp, "v": combined_value})
            points[cur] = points[cur][-600:]

        save_db_document(chart_history_collection, {
            "session": current_session_label,
            "session_date": current_date_str,
            "source_url": SOURCE_URL,
            "points": points
        }, "chart_state_doc")
    except Exception as e:
        print(f"Chart Snapshot Error: {str(e)}")

def weekend_override_on():
    """Testing switch: set the environment variable FORCE_WEEKEND_FETCH=1 to fetch while the market is closed."""
    return os.environ.get("FORCE_WEEKEND_FETCH", "").strip() == "1"

def is_market_closed(ny_now):
    if weekend_override_on():
        return False
    weekday = ny_now.weekday()
    return (
        weekday == 5 or
        (weekday == 4 and ny_now.hour >= 17) or
        (weekday == 6 and ny_now.hour < 17)
    )

def kill_process_tree(proc):
    """Kills the worker AND the node/chromium children it spawned (no orphaned browsers)."""
    try:
        if hasattr(os, "killpg"):
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        else:
            proc.kill()
    except Exception:
        pass

def run_scrape_subprocess():
    """
    Runs the Playwright scrape in a separate process with a HARD timeout.
    A hung browser can no longer freeze the scheduler: it is killed and the slot moves on.
    """
    cmd = [sys.executable, os.path.abspath(__file__), "--scrape-worker"]
    kwargs = {"stdout": subprocess.PIPE, "stderr": subprocess.STDOUT, "text": True}
    if hasattr(os, "setsid"):
        kwargs["start_new_session"] = True
    proc = subprocess.Popen(cmd, **kwargs)
    try:
        out, _ = proc.communicate(timeout=SCRAPE_TIMEOUT_SEC)
    except subprocess.TimeoutExpired:
        kill_process_tree(proc)
        partial = ""
        try:
            partial, _ = proc.communicate(timeout=5)
        except Exception:
            pass
        tail = [l[:300] for l in (partial or "").splitlines()[-40:]]
        print(f"FastBull scrape exceeded {SCRAPE_TIMEOUT_SEC}s -- browser killed. Last worker output: {tail}")
        set_status(last_worker_returncode="timeout", last_worker_output_tail=tail)
        return None

    lines = (out or "").splitlines()
    set_status(last_worker_returncode=proc.returncode,
               last_worker_output_tail=[l[:300] for l in lines[-40:]])
    result = None
    for line in lines:
        if line.startswith(RESULT_MARKER):
            try:
                result = json.loads(line[len(RESULT_MARKER):])
            except ValueError:
                result = None
        elif line.strip():
            print(f"[scrape-worker] {line}")
    return result or None

def execute_scrape_cycle():
    """Performs a single complete scrape, database update, and baseline set."""
    try:
        ny_now = get_ny_time()
        current_date_str = ny_now.strftime("%Y-%m-%d")
        current_session_label, session_anchor_hour = get_current_session_details(ny_now)

        result = run_scrape_subprocess()
        symbols = (result or {}).get("symbols") or None
        if result:
            set_status(last_reading_via=result.get("via"), orientation_assumed=result.get("assumed"),
                       reading_mode=result.get("mode"))
        if symbols and not all(p in symbols for p in USD_PAIRS):
            print("Incomplete reading (a USD pair is missing) -- discarded.")
            symbols = None

        if symbols:
            # First reading after a long gap (the weekend pause, or an outage of 36h+): start a fresh session,
            # so reference points from before the gap never leak into the new session's shifts and charts.
            prev_epoch = load_db_document(cache_collection).get("last_fetch_epoch")
            after_long_gap = bool(prev_epoch) and (ny_now.timestamp() - float(prev_epoch)) >= 36 * 3600

            save_db_document(cache_collection, {
                "last_fetch_time": ny_now.strftime("%Y-%m-%d %H:%M:%S"),
                "last_fetch_epoch": ny_now.timestamp(),
                "source_url": SOURCE_URL,
                "live_pairs": symbols
            }, "state_doc")

            stored_baseline = load_db_document(baseline_collection)
            session_did_change = (
                stored_baseline.get("active_session") != current_session_label or
                (stored_baseline.get("baseline_date") != current_date_str and current_session_label == "ASIA") or
                not stored_baseline.get("volumes") or
                stored_baseline.get("source_url") != SOURCE_URL or
                after_long_gap
            )
            if session_did_change:
                save_db_document(baseline_collection, {
                    "baseline_date": current_date_str,
                    "active_session": current_session_label,
                    "anchor_hour": session_anchor_hour,
                    "source_url": SOURCE_URL,
                    "volumes": symbols
                }, "state_doc")

            stored_daily_baseline = load_db_document(daily_baseline_collection, "daily_state_doc")
            current_daily_anchor_date = ny_now.strftime("%Y-%m-%d") if ny_now.hour >= 17 else (ny_now - datetime.timedelta(days=1)).strftime("%Y-%m-%d")

            if (not stored_daily_baseline or
                    stored_daily_baseline.get("daily_anchor_date") != current_daily_anchor_date or
                    stored_daily_baseline.get("source_url") != SOURCE_URL):
                save_db_document(daily_baseline_collection, {
                    "daily_anchor_date": current_daily_anchor_date,
                    "source_url": SOURCE_URL,
                    "volumes": symbols,
                    "captured_at": ny_now.strftime("%Y-%m-%d %H:%M:%S")
                }, "daily_state_doc")

            if after_long_gap:
                save_db_document(chart_history_collection, {"session": "RESET", "points": {}}, "chart_state_doc")
            record_chart_snapshot(symbols, current_session_label, current_date_str, ny_now)
            return symbols
    except Exception as e:
        print(f"Scrape Cycle Execution Error: {str(e)}")
    return None

# --- CROSS-PROCESS LEASE (prevents duplicate browsers if several workers/instances run) ---
def acquire_lease(force=False):
    now = datetime.datetime.now(datetime.timezone.utc)
    try:
        if force:
            # Startup after a deploy: any older lease belongs to the instance being replaced.
            lock_collection.update_one(
                {"_id": "scrape_lock"},
                {"$set": {"holder": HOLDER_ID, "expires_at": now + datetime.timedelta(seconds=LEASE_TTL_SEC)}},
                upsert=True
            )
            return True
        lock_collection.find_one_and_update(
            {"_id": "scrape_lock", "$or": [{"expires_at": {"$lt": now}}, {"holder": HOLDER_ID}]},
            {"$set": {"holder": HOLDER_ID, "expires_at": now + datetime.timedelta(seconds=LEASE_TTL_SEC)}},
            upsert=True,
            return_document=ReturnDocument.AFTER
        )
        return True
    except DuplicateKeyError:
        return False   # someone else holds a live lease
    except Exception as e:
        print(f"Lease Acquire Error: {str(e)}")
        return False

def release_lease():
    try:
        lock_collection.update_one(
            {"_id": "scrape_lock", "holder": HOLDER_ID},
            {"$set": {"expires_at": datetime.datetime.fromtimestamp(0, tz=datetime.timezone.utc)}}
        )
    except Exception:
        pass

def run_scrape_guarded(scheduled=None, startup=False):
    """
    One scrape slot: single-flight, retried, market-hours aware.
    startup=True (right after a deploy/restart) ignores any old lease and the slot de-duplication,
    so a fresh scrape always happens immediately.
    Returns the symbols dict, or None (closed market / skipped / failed).
    """
    set_status(last_attempt_utc=utc_now().isoformat())
    if not scrape_mutex.acquire(blocking=False):
        print("A scrape is already running in this process -- skipping.")
        set_status(last_outcome="skipped: scrape already running in this process")
        return None
    try:
        if not acquire_lease(force=startup):
            print("Another instance holds the scrape lease -- skipping.")
            set_status(last_outcome="skipped: another instance holds the lease")
            return None
        try:
            if scheduled is not None and not startup:
                last_epoch = load_db_document(cache_collection).get("last_fetch_epoch", 0)
                if last_epoch >= scheduled.timestamp():
                    print("This slot was already fetched by another worker -- skipping.")
                    set_status(last_outcome="skipped: slot already fetched by another worker")
                    return None

            for attempt in range(1, MAX_ATTEMPTS_PER_SLOT + 1):
                if is_market_closed(get_ny_time()):
                    print("Weekend pause: Forex market closed, skipping scrape cycle.")
                    set_status(last_outcome="skipped: forex market closed (weekend pause)")
                    return None
                symbols = execute_scrape_cycle()
                if symbols:
                    set_status(last_outcome=f"success: {len(symbols)} symbols",
                               last_success_utc=utc_now().isoformat())
                    return symbols
                if attempt < MAX_ATTEMPTS_PER_SLOT:
                    print(f"Scrape attempt {attempt}/{MAX_ATTEMPTS_PER_SLOT} returned nothing -- retrying in {RETRY_DELAY_SEC}s.")
                    time.sleep(RETRY_DELAY_SEC)
            print("All scrape attempts for this slot failed; waiting for next slot.")
            set_status(last_outcome=f"failed: {MAX_ATTEMPTS_PER_SLOT} attempts returned no data")
            return None
        finally:
            release_lease()
    finally:
        scrape_mutex.release()

# --- BACKGROUND SCHEDULER WORKER ---
def utc_now():
    return datetime.datetime.now(datetime.timezone.utc)

def next_slot_after(dt):
    """Next :01/:11/:21/... boundary strictly after dt (UTC minutes align with NY: whole-hour offset)."""
    base = dt.replace(second=0, microsecond=0)
    cand = base + datetime.timedelta(minutes=(SLOT_MINUTE_OFFSET - base.minute) % 10)
    if cand <= dt:
        cand += datetime.timedelta(minutes=10)
    return cand

def run_background_state_scheduler():
    """
    Deadline-based loop: every slot is guaranteed to fire (no 60-second window to miss),
    late wake-ups (host suspended/throttled) trigger an immediate catch-up scrape,
    and a stuck scrape can't block the loop thanks to the subprocess hard timeout.
    """
    print("Executing immediate startup scrape cycle...")
    set_status(scheduler_loop_heartbeat_utc=utc_now().isoformat())
    try:
        run_scrape_guarded(startup=True)
    except Exception as e:
        print(f"Startup Scrape Error: {str(e)}")
        set_status(last_outcome=f"startup error: {e}")

    next_run = next_slot_after(utc_now())
    while True:
        try:
            now = utc_now()
            set_status(scheduler_loop_heartbeat_utc=now.isoformat())
            if now >= next_run:
                scheduled = next_run
                lateness = (now - scheduled).total_seconds()
                if lateness > 60:
                    print(f"Scheduler woke {int(lateness)}s late -- running catch-up scrape now.")
                run_scrape_guarded(scheduled)
                now = utc_now()
                # After a late wake-up, don't replay every missed slot: one fresh scrape is enough.
                next_run = next_slot_after(now if lateness > 60 else scheduled)
        except Exception as e:
            print(f"Scheduler Loop Error: {str(e)}")
            set_status(last_outcome=f"scheduler error: {e}")

        sleep_for = (next_run - utc_now()).total_seconds()
        time.sleep(max(0.5, min(5.0, sleep_for)))

# --- THREAD CONTROL & LOCK ---
background_engine_thread = None
scheduler_lock = threading.Lock()

def start_background_scheduler():
    global background_engine_thread
    with scheduler_lock:
        if background_engine_thread is None or not background_engine_thread.is_alive():
            background_engine_thread = threading.Thread(target=run_background_state_scheduler, daemon=True)
            background_engine_thread.start()
            print("Background scheduler thread started successfully.")

@app.before_request
def ensure_background_engine_running():
    start_background_scheduler()

if not WORKER_MODE:
    start_background_scheduler()

def process_sentiment_matrix():
    """USD pairs only: each currency uses its own USD pair; USD is the average of the 7 USD pairs."""
    ny_now = get_ny_time()
    cached_data = load_db_document(cache_collection)
    live_pairs = {str(k): v for k, v in cached_data.get("live_pairs", {}).items()}
    stored_baseline = load_db_document(baseline_collection)
    baseline_volumes = stored_baseline.get("volumes", {})
    stored_daily_baseline = load_db_document(daily_baseline_collection, "daily_state_doc")
    daily_baseline_volumes = stored_daily_baseline.get("volumes", {})

    majors = ["EUR", "GBP", "USD", "AUD", "NZD", "CAD", "CHF", "JPY"]
    tracked_assets = majors + ["GOLD"]

    abs_long_pct_sum = {asset: 0.0 for asset in tracked_assets}
    abs_pair_counts = {asset: 0 for asset in tracked_assets}
    sess_long_delta, sess_short_delta = {a: 0.0 for a in tracked_assets}, {a: 0.0 for a in tracked_assets}
    daily_long_delta, daily_short_delta = {a: 0.0 for a in tracked_assets}, {a: 0.0 for a in tracked_assets}

    for name, live in live_pairs.items():
        cleaned_name = clean_symbol_key(name)
        l_long, l_short = float(live.get("long", 0)), float(live.get("short", 0))
        total_live = l_long + l_short

        b_val = baseline_volumes.get(name, {})
        d_val = daily_baseline_volumes.get(name, {})

        b_long = get_safe_volume(b_val, "long", "longVolume", l_long)
        b_short = get_safe_volume(b_val, "short", "shortVolume", l_short)

        d_long = get_safe_volume(d_val, "longVolume", "long", l_long)
        d_short = get_safe_volume(d_val, "shortVolume", "short", l_short)

        if cleaned_name == "xauusd":
            if total_live > 0: abs_long_pct_sum["GOLD"] = (l_long / total_live)
            abs_pair_counts["GOLD"] = 1
            sess_long_delta["GOLD"] = (l_long - b_long)
            sess_short_delta["GOLD"] = (l_short - b_short)
            daily_long_delta["GOLD"] = (l_long - d_long)
            daily_short_delta["GOLD"] = (l_short - d_short)
            continue

        if len(cleaned_name) != 6: continue
        base, quote = cleaned_name[0:3].upper(), cleaned_name[3:6].upper()

        if base in majors and quote in majors:
            if "USD" not in (base, quote):
                continue
            if total_live > 0:
                abs_long_pct_sum[base] += (l_long / total_live); abs_pair_counts[base] += 1
                abs_long_pct_sum[quote] += (l_short / total_live); abs_pair_counts[quote] += 1

            sess_long_delta[base] += (l_long - b_long); sess_short_delta[base] += (l_short - b_short)
            sess_long_delta[quote] += (l_short - b_short); sess_short_delta[quote] += (l_long - b_long)

            daily_long_delta[base] += (l_long - d_long); daily_short_delta[base] += (l_short - d_short)
            daily_long_delta[quote] += (l_short - d_short); daily_short_delta[quote] += (l_long - d_long)

    if abs_pair_counts["USD"] > 0:
        # USD = average of its pairs, keeping the delta scale comparable with the single-pair currencies
        n_usd = abs_pair_counts["USD"]
        for d in (sess_long_delta, sess_short_delta, daily_long_delta, daily_short_delta):
            d["USD"] /= n_usd

    currency_scores, daily_currency_scores, combined_currency_scores, bias_output = {}, {}, {}, []

    for cur in tracked_assets:
        count = abs_pair_counts[cur]
        inv_long_ratio = (abs_long_pct_sum[cur] / count) if count > 0 else 0.5
        display_name = "Gold" if cur == "GOLD" else cur
        bias_output.append({"currency": display_name, "long_pct": round(inv_long_ratio * 100, 1), "bias_label": "BULLISH" if inv_long_ratio >= 0.5 else "BEARISH"})

        # Active Session Calculation
        net_shift = sess_long_delta[cur] - sess_short_delta[cur]
        formatted_score = round(net_shift, 2)
        status_str = "UP" if formatted_score > 0 else ("DOWN" if formatted_score < 0 else ("UP" if inv_long_ratio >= 0.5 else "DOWN"))
        currency_scores[cur] = {"currency": display_name, "value": abs(formatted_score), "status": status_str}

        # Daily (24H) Calculation
        d_net_shift = daily_long_delta[cur] - daily_short_delta[cur]
        d_formatted_score = round(d_net_shift, 2)
        d_status_str = "UP" if d_formatted_score > 0 else ("DOWN" if d_formatted_score < 0 else ("UP" if inv_long_ratio >= 0.5 else "DOWN"))
        daily_currency_scores[cur] = {"currency": display_name, "value": abs(d_formatted_score), "status": d_status_str}

        # Combined (24H + Active Session) Calculation
        c_net_shift = net_shift + d_net_shift
        c_formatted_score = round(c_net_shift, 2)
        c_status_str = "UP" if c_formatted_score > 0 else ("DOWN" if c_formatted_score < 0 else ("UP" if inv_long_ratio >= 0.5 else "DOWN"))
        combined_currency_scores[cur] = {"currency": display_name, "value": abs(c_formatted_score), "status": c_status_str}

    return {
        "top_4_up": [x for x in sorted(list(currency_scores.values()), key=lambda x: x['value'], reverse=True) if x['status'] == "UP"],
        "bottom_4_down": [x for x in sorted(list(currency_scores.values()), key=lambda x: x['value'], reverse=False) if x['status'] == "DOWN"],
        "daily_top_4_up": [x for x in sorted(list(daily_currency_scores.values()), key=lambda x: x['value'], reverse=True) if x['status'] == "UP"],
        "daily_bottom_4_down": [x for x in sorted(list(daily_currency_scores.values()), key=lambda x: x['value'], reverse=False) if x['status'] == "DOWN"],
        "combined_top_4_up": [x for x in sorted(list(combined_currency_scores.values()), key=lambda x: x['value'], reverse=True) if x['status'] == "UP"],
        "combined_bottom_4_down": [x for x in sorted(list(combined_currency_scores.values()), key=lambda x: x['value'], reverse=False) if x['status'] == "DOWN"],
        "absolute_bias": sorted(bias_output, key=lambda x: x['long_pct'], reverse=True),
        "ny_time": ny_now.strftime("%I:%M:%S %p"),
        "api_sync_time": cached_data.get("last_fetch_time", "Syncing..."),
        "active_session": get_current_session_details(ny_now)[0],
        "baseline_set_at": f"{stored_baseline.get('active_session')} Open ({stored_baseline.get('anchor_hour')}:00 NY)" if stored_baseline.get('active_session') else "Init"
    }

# --- ADAPTIVE FLOW SIGNALS (Crowd Pressure Engine) ---
# Contrarian logic on the data already in this app. 'cpi' = crowd stretch (-100..+100): positive = crowd long. Pure function: reads the session chart series and the
# absolute bias, stores nothing. Experimental: nothing here has been validated against price.
FLOW_MIN_POINTS = 10        # distinct updates needed this session before a currency is scored
FLOW_FLOOR = 55.0           # minimum crowd stretch (-100..+100) to count as stretched
FLOW_A_MIN = 70.0           # stretch needed for an A-grade leg
FLOW_PAIR_MIN = 45.0        # minimum pair strength to be listed
FLOW_LEAN_MIN = 5.0         # the crowd must also lean at least this many points off 50% long
FLOW_ASSETS = ["EUR", "GBP", "USD", "AUD", "NZD", "CAD", "CHF", "JPY", "GOLD"]
FLOW_STANDARD_PAIRS = (
    "EURUSD", "GBPUSD", "AUDUSD", "NZDUSD", "USDCAD", "USDCHF", "USDJPY",
    "EURGBP", "EURAUD", "EURNZD", "EURCAD", "EURCHF", "EURJPY",
    "GBPAUD", "GBPNZD", "GBPCAD", "GBPCHF", "GBPJPY",
    "AUDNZD", "AUDCAD", "AUDCHF", "AUDJPY", "NZDCAD", "NZDCHF", "NZDJPY",
    "CADCHF", "CADJPY", "CHFJPY",
)

def _flow_sign(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)

def _flow_percentile(values, q):
    if not values:
        return 0.0
    s = sorted(values)
    return s[int(round(q * (len(s) - 1)))]

def build_flow_signals(chart_history, absolute_bias, usd_only=False):
    import math
    try:
        lean_by_asset = {str(b.get("currency", "")).upper(): float(b.get("long_pct", 50.0)) for b in (absolute_bias or [])}
        rows = {}
        for a in FLOW_ASSETS:
            vals = []
            for p in ((chart_history or {}).get(a) or []):
                try:
                    v = float(p.get("v"))
                except (TypeError, ValueError, AttributeError):
                    continue
                if not vals or v != vals[-1]:      # one entry per real change, whatever the update cadence
                    vals.append(v)
            vals = vals[-120:]
            n = len(vals)
            row = {"key": a, "name": "Gold" if a == "GOLD" else a, "n": n, "ready": n >= FLOW_MIN_POINTS,
                   "lean": round(lean_by_asset.get(a, 50.0), 1), "cpi": 0.0, "imp": 0.0, "acc": 0.0,
                   "state": "WARMING", "action": "", "grade": ""}
            if row["ready"]:
                diffs = [vals[i] - vals[i - 1] for i in range(1, n)]
                var = diffs[0] ** 2
                for d in diffs[1:]:
                    var = 0.94 * var + 0.06 * d * d              # adaptive volatility of the flow
                sigma = math.sqrt(var) or 1e-9
                step = sigma * math.sqrt(3.0)
                imp = (vals[-1] - vals[-4]) / step              # impulse: last 3 changes, volatility-normalised
                prev = (vals[-4] - vals[-7]) / step
                acc = imp - prev                                # acceleration of the flow
                span = min(12, n - 1)                           # stretch: how far the crowd has moved lately
                disp = (vals[-1] - vals[-1 - span]) / (sigma * math.sqrt(span))
                stretch = 100.0 * (0.5 * math.tanh(disp / 2.5) + 0.5 * math.tanh((row["lean"] - 50.0) / 15.0))
                agree = _flow_sign(disp) == _flow_sign(row["lean"] - 50.0) and abs(row["lean"] - 50.0) >= FLOW_LEAN_MIN
                row.update({"cpi": stretch, "imp": imp, "acc": acc, "agree": agree})
            rows[a] = row

        ready_ccy = [rows[a] for a in FLOW_ASSETS[:8] if rows[a]["ready"]]
        thr = max(FLOW_FLOOR, _flow_percentile([abs(r["cpi"]) for r in ready_ccy], 0.75)) if ready_ccy else FLOW_FLOOR

        for r in rows.values():
            if not r["ready"]:
                continue
            c, imp, acc = r["cpi"], r["imp"], r["acc"]
            d = _flow_sign(c)
            if abs(c) < thr:
                r["state"], r["action"] = "NEUTRAL", ""
            elif not r.get("agree"):
                r["state"], r["action"] = "MIXED", "Mixed: positioning and flow disagree"
            elif abs(imp) < 0.5:
                r["state"] = "FADE ZONE"
            elif _flow_sign(imp) != d:
                r["state"], r["action"] = "UNWINDING", "Late: the crowd is already unwinding"
            elif acc * d > 0.15 and abs(imp) >= 1.0:
                r["state"], r["action"] = "BUILDING", "Wait: the crowd is still piling in"
            else:
                r["state"] = "FADE ZONE"
            if r["state"] == "FADE ZONE":
                r["action"] = ("SELL bias: crowd long, flow stalling" if c > 0 else "BUY bias: crowd short, flow stalling")
                r["grade"] = "A" if abs(c) >= max(thr, FLOW_A_MIN) else "B"

        def leg_text(r):
            crowd = "long" if r["cpi"] > 0 else "short"
            flow = "flow stalling" if r["state"] == "FADE ZONE" else "still piling in"
            return f"{r['name']} crowd {crowd} ({r['cpi']:+.0f}, {flow})"

        pairs = []
        for pair in FLOW_STANDARD_PAIRS:
            base, quote = pair[:3], pair[3:]
            if usd_only and "USD" not in (base, quote):
                continue
            rb, rq = rows.get(base), rows.get(quote)
            if not rb or not rq or not rb["ready"] or not rq["ready"]:
                continue
            spread = rq["cpi"] - rb["cpi"]
            if spread == 0:
                continue
            direction = "BUY" if spread > 0 else "SELL"
            sup_b = (rb["cpi"] < 0) if direction == "BUY" else (rb["cpi"] > 0)
            sup_q = (rq["cpi"] > 0) if direction == "BUY" else (rq["cpi"] < 0)
            live = ("FADE ZONE", "BUILDING")
            conflicting = [r for r, sup in ((rb, sup_b), (rq, sup_q)) if not sup and r["state"] in live]
            fade = [r for r, sup in ((rb, sup_b), (rq, sup_q)) if sup and r["state"] == "FADE ZONE"]
            build = [r for r, sup in ((rb, sup_b), (rq, sup_q)) if sup and r["state"] == "BUILDING"]
            if conflicting or not (fade or build):
                continue
            strength = min(100.0, abs(spread) / 2.0)
            if strength < FLOW_PAIR_MIN:
                continue
            graded = ("A" if (len(fade) == 2 or strength >= 65.0) else "B")
            status = "WATCH" if build else ("ACTIVE" if graded == "A" else "FORMING")
            grade = graded if not build else ""
            pairs.append({"pair": pair, "direction": direction, "strength": round(strength), "status": status,
                          "grade": grade, "reason": " | ".join(leg_text(r) for r in (fade + build))})
        order = {"ACTIVE": 0, "FORMING": 1, "WATCH": 2}
        pairs.sort(key=lambda p: (order[p["status"]], -p["strength"]))
        pairs = pairs[:5]

        active = [p for p in pairs if p["status"] == "ACTIVE"]
        if active:
            headline, hclass = f"{len(active)} active setup(s). Top: {active[0]['direction']} {active[0]['pair']} (grade A, strength {active[0]['strength']})", "fs-good"
        elif any(p["status"] == "FORMING" for p in pairs):
            f0 = [p for p in pairs if p["status"] == "FORMING"][0]
            headline, hclass = f"Setups forming (grade B). Top: {f0['direction']} {f0['pair']} (strength {f0['strength']})", "fs-mid"
        elif pairs:
            headline, hclass = "Crowd still piling in: wait for the flow to stall", "fs-mid"
        else:
            headline, hclass = "No stretched crowd with stalling flow: stay flat", "fs-flat"

        assets = sorted([r for r in rows.values() if r["ready"]], key=lambda r: -abs(r["cpi"])) + \
                 [r for r in rows.values() if not r["ready"]]
        for r in assets:
            r["cpi_i"] = int(round(r["cpi"]))
        return {"ready": len(ready_ccy) >= 5, "n_ready": len(ready_ccy), "n_total": 8, "min_points": FLOW_MIN_POINTS,
                "threshold": round(thr), "assets": assets, "pairs": pairs, "headline": headline,
                "headline_class": hclass, "error": None}
    except Exception as e:
        return {"ready": False, "n_ready": 0, "n_total": 8, "min_points": FLOW_MIN_POINTS, "threshold": 0,
                "assets": [], "pairs": [], "headline": "", "headline_class": "fs-flat", "error": str(e)[:120]}


DASHBOARD_HTML = """
<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>XM Speculative Sentiment Matrix Terminal</title>
    <style>
        body { background-color: #0b0e14; color: #e2e8f0; font-family: -apple-system, sans-serif; margin: 0; padding: 25px; }
        .container { max-width: 1300px; margin: 0 auto; }
        .header { display: flex; justify-content: space-between; align-items: center; border-bottom: 1px solid #1e293b; padding-bottom: 15px; margin-bottom: 25px; }
        h1 { margin: 0; font-size: 22px; color: #f59e0b; font-weight: 700; }
        h2 { font-size: 13px; color: #94a3b8; margin-bottom: 15px; text-transform: uppercase; }
        .session-tracker-bar { display: flex; gap: 10px; margin-bottom: 25px; }
        .session-card { flex: 1; padding: 12px; border-radius: 8px; text-align: center; font-size: 12px; font-weight: 700; background-color: #111827; border: 1px solid #1f2937; color: #475569; }
        .active-session-live { background-color: #78350f; border: 2px solid #f59e0b; color: #fef3c7; }
        .section-split { display: flex; flex-direction: row; gap: 25px; width: 100%; align-items: flex-start; }
        .panel { background-color: #111827; border: 1px solid #1f1f23; border-radius: 10px; padding: 20px; flex: 1; }
        .column-stack { flex: 1; display: flex; flex-direction: column; gap: 25px; }
        .grid-row { display: grid; grid-template-columns: repeat(4, 1fr); gap: 12px; }
        .grid-box { background-color: #1f2937; border-radius: 8px; padding: 15px; text-align: center; border-top: 3px solid #374151; }
        .border-up { border-top-color: #10b981; }
        .border-down { border-top-color: #ef4444; }
        .currency-txt { font-size: 16px; font-weight: 700; }
        .value-box { font-size: 18px; font-weight: 800; display: block; margin: 5px 0; }
        .badge { padding: 2px 8px; border-radius: 4px; font-size: 11px; font-weight: 700; }
        .bias-list { display: flex; flex-direction: column; }
        .data-row { display: flex; align-items: center; padding: 11px 10px; border-bottom: 1px solid #1f2937; gap: 12px; }
        .bar-container { width: 100px; background: #334155; height: 8px; border-radius: 4px; }
        .bar-fill { height: 100%; border-radius: 4px; }
        .chart-grid { display: grid; grid-template-columns: repeat(3, 1fr); gap: 15px; margin-top: 5px; }
        .chart-box { background-color: #1f2937; border-radius: 8px; padding: 12px; }
        .chart-label { font-size: 13px; font-weight: 700; color: #e2e8f0; margin-bottom: 6px; }
        .chart-canvas-wrap { position: relative; height: 90px; }
        .view-note { font-size: 11px; color: #64748b; margin-top: 6px; max-width: 520px; }
        .fs-sub { font-size: 12px; color: #94a3b8; margin: 4px 0 14px; max-width: 920px; line-height: 1.5; }
        .fs-warn { font-size: 13px; color: #fbbf24; background: rgba(251, 191, 36, 0.08); border: 1px solid rgba(251, 191, 36, 0.25); padding: 10px 12px; border-radius: 8px; }
        .fs-headline { font-size: 15px; font-weight: 800; padding: 10px 14px; border-radius: 8px; margin-bottom: 14px; }
        .fs-good { background: rgba(16, 185, 129, 0.12); color: #34d399; border: 1px solid rgba(16, 185, 129, 0.35); }
        .fs-mid { background: rgba(245, 158, 11, 0.10); color: #fbbf24; border: 1px solid rgba(245, 158, 11, 0.30); }
        .fs-flat { background: #1f2937; color: #94a3b8; border: 1px solid #334155; }
        .fs-cards { display: grid; grid-template-columns: repeat(auto-fill, minmax(270px, 1fr)); gap: 12px; margin-bottom: 16px; }
        .fs-card { background: #1f2937; border-radius: 8px; padding: 12px 14px; border-left: 4px solid #475569; }
        .fs-card.fs-buy { border-left-color: #10b981; }
        .fs-card.fs-sell { border-left-color: #ef4444; }
        .fs-card.fs-dim { opacity: 0.65; }
        .fs-card-top { display: flex; align-items: baseline; gap: 10px; }
        .fs-pair { font-size: 18px; font-weight: 800; color: #f1f5f9; }
        .fs-dir { font-size: 13px; font-weight: 800; }
        .fs-buy .fs-dir { color: #34d399; }
        .fs-sell .fs-dir { color: #f87171; }
        .fs-tag { margin-left: auto; font-size: 10px; font-weight: 800; letter-spacing: 0.5px; padding: 2px 7px; border-radius: 4px; background: rgba(245, 158, 11, 0.15); color: #f59e0b; }
        .fs-meter { height: 6px; background: #334155; border-radius: 3px; margin: 9px 0 7px; }
        .fs-meter-fill { height: 100%; border-radius: 3px; background: #f59e0b; }
        .fs-why { font-size: 11.5px; color: #94a3b8; line-height: 1.45; }
        .fs-none { font-size: 13px; color: #94a3b8; padding: 6px 2px; }
        .fs-table { width: 100%; border-collapse: collapse; font-size: 13px; }
        .fs-table th { text-align: left; font-size: 11px; color: #64748b; font-weight: 700; padding: 6px 8px; border-bottom: 1px solid #1f2937; }
        .fs-table td { padding: 8px; border-bottom: 1px solid #1f2937; color: #cbd5e1; vertical-align: middle; }
        .fs-bar { position: relative; width: 150px; height: 10px; background: #334155; border-radius: 5px; flex: none; }
        .fs-bar-mid { position: absolute; left: 50%; top: -2px; bottom: -2px; width: 1px; background: #64748b; }
        .fs-bar-fill { position: absolute; top: 0; bottom: 0; border-radius: 5px; }
        .fs-bar-fill.pos { left: 50%; background: #ef4444; }
        .fs-bar-fill.neg { right: 50%; background: #10b981; }
        .fs-state { font-size: 10px; font-weight: 800; padding: 2px 7px; border-radius: 4px; background: #334155; color: #cbd5e1; white-space: nowrap; }
        .fs-state.fade-zone { background: rgba(245, 158, 11, 0.18); color: #fbbf24; }
        .fs-state.building { background: rgba(59, 130, 246, 0.18); color: #60a5fa; }
        .fs-state.unwinding { background: rgba(168, 85, 247, 0.18); color: #c084fc; }
        .fs-legend { font-size: 11px; color: #64748b; margin-top: 12px; line-height: 1.7; }
    </style>
</head>
<body>
    <div class="container">
        <div class="header">
            <div><h1>XM Speculative Sentiment Matrix Terminal</h1><div style="font-size: 12px; color: #64748b;">Active Anchor: {{ data.baseline_set_at }}</div>
                <div class="view-note">USD pairs only: each currency uses its own USD pair (USDCAD, USDCHF, USDJPY reversed); USD is the average of all 7. Source: FXSSI, XM broker.</div>
            </div>
            <div style="text-align: right; font-size: 12px; color: #64748b;">Sync: {{ data.api_sync_time }}<br>NY Time: {{ data.ny_time }}</div>
        </div>
        
        <div class="session-tracker-bar">
            <div class="session-card {{ 'active-session-live' if data.active_session == 'ASIA' else '' }}">ASIA SESSION OPEN</div>
            <div class="session-card {{ 'active-session-live' if data.active_session == 'LONDON' else '' }}">LONDON SESSION OPEN</div>
            <div class="session-card {{ 'active-session-live' if data.active_session == 'NEW YORK' else '' }}">NEW YORK SESSION OPEN</div>
        </div>

        <div class="section-split">
            <div class="column-stack">
                <div class="panel">
                    <h2>Cumulative 24H Daily Sentiment</h2>
                    <div class="grid-row">{% for item in data.daily_top_4_up %}<div class="grid-box border-up"><span class="currency-txt">{{ item.currency }}</span><span class="value-box" style="color: #10b981;">{{ item.value }}</span><span class="badge" style="color:#10b981;">UP</span></div>{% endfor %}</div>
                    <div class="grid-row" style="margin-top:10px;">{% for item in data.daily_bottom_4_down %}<div class="grid-box border-down"><span class="currency-txt">{{ item.currency }}</span><span class="value-box" style="color: #ef4444;">{{ item.value }}</span><span class="badge" style="color:#ef4444;">DOWN</span></div>{% endfor %}</div>
                </div>
                <div class="panel">
                    <h2>Total Combined Sentiment (24H + Session)</h2>
                    <div class="grid-row">{% for item in data.combined_top_4_up %}<div class="grid-box border-up"><span class="currency-txt">{{ item.currency }}</span><span class="value-box" style="color: #10b981;">{{ item.value }}</span><span class="badge" style="color:#10b981;">UP</span></div>{% endfor %}</div>
                    <div class="grid-row" style="margin-top:10px;">{% for item in data.combined_bottom_4_down %}<div class="grid-box border-down"><span class="currency-txt">{{ item.currency }}</span><span class="value-box" style="color: #ef4444;">{{ item.value }}</span><span class="badge" style="color:#ef4444;">DOWN</span></div>{% endfor %}</div>
                </div>
            </div>
            <div class="column-stack">
                <div class="panel">
                    <h2>Active Session Value Shifts</h2>
                    <div class="grid-row">{% for item in data.top_4_up %}<div class="grid-box border-up"><span class="currency-txt">{{ item.currency }}</span><span class="value-box" style="color: #10b981;">{{ item.value }}</span><span class="badge" style="color:#10b981;">UP</span></div>{% endfor %}</div>
                    <div class="grid-row" style="margin-top:10px;">{% for item in data.bottom_4_down %}<div class="grid-box border-down"><span class="currency-txt">{{ item.currency }}</span><span class="value-box" style="color: #ef4444;">{{ item.value }}</span><span class="badge" style="color:#ef4444;">DOWN</span></div>{% endfor %}</div>
                </div>
                <div class="panel">
                    <h2>Absolute Retail Positioning Bias (Total Inventory)</h2>
                    <div class="bias-list">
                        {% for item in data.absolute_bias %}
                        <div class="data-row">
                            <span class="currency-txt" style="min-width: 50px;">{{ item.currency }}</span>
                            <span style="font-size: 14px; color: #f1f5f9; margin-right: 10px; min-width: 45px; text-align: right;">{{ item.long_pct }}%</span>
                            <div class="bar-container"><div class="bar-fill" style="width: {{ item.long_pct }}%; background-color: {% if item.long_pct >= 50.0 %}#f59e0b{% else %}#38bdf8{% endif %};"></div></div>
                            <span class="badge" style="margin-left: 10px; background: rgba(245, 158, 11, 0.1); color: #f59e0b;">{{ item.bias_label }}</span>
                        </div>
                        {% endfor %}
                    </div>
                </div>
            </div>
        </div>

        <!-- Adaptive Flow Signals (Crowd Pressure Engine) -->
        <div class="panel" style="margin-top: 25px;">
            <h2>Adaptive Flow Signals &middot; Crowd Pressure Engine</h2>
            <div class="fs-sub">Contrarian engine. For every currency it measures how stretched the crowd is (recent move plus long %), then checks whether the crowd's flow is still building or has stalled, and pairs the most stretched crowds against each other. It re-computes on every update and its thresholds adapt to the current volatility of the flow.</div>
            {% if flow.error %}
            <div class="fs-warn">Signal engine unavailable: {{ flow.error }}</div>
            {% elif not flow.ready %}
            <div class="fs-warn">Warming up: {{ flow.n_ready }} of {{ flow.n_total }} currencies have enough readings so far (each needs {{ flow.min_points }} distinct updates in this session). Signals appear automatically.</div>
            {% else %}
            <div class="fs-headline {{ flow.headline_class }}">{{ flow.headline }}</div>
            <div class="fs-cards">
                {% for p in flow.pairs %}
                <div class="fs-card {{ 'fs-buy' if p.direction == 'BUY' else 'fs-sell' }} {{ 'fs-dim' if p.status != 'ACTIVE' else '' }}">
                    <div class="fs-card-top"><span class="fs-pair">{{ p.pair }}</span><span class="fs-dir">{{ p.direction }}</span><span class="fs-tag">{{ p.status }}{% if p.grade %} &middot; {{ p.grade }}{% endif %}</span></div>
                    <div class="fs-meter"><div class="fs-meter-fill" style="width: {{ p.strength }}%;"></div></div>
                    <div class="fs-why">Strength {{ p.strength }} &middot; {{ p.reason }}</div>
                </div>
                {% endfor %}
                {% if not flow.pairs %}<div class="fs-none">No pair has a stretched crowd with stalling flow right now. Waiting is a position.</div>{% endif %}
            </div>
            <div style="overflow-x: auto;">
                <table class="fs-table">
                    <tr><th>Asset</th><th>Crowd stretch (long +)</th><th>State</th><th>Flow impulse</th><th>Long %</th><th>Read</th></tr>
                    {% for r in flow.assets %}
                    <tr>
                        <td><b>{{ r.name }}</b></td>
                        {% if r.ready %}
                        <td><div style="display: flex; align-items: center; gap: 10px;"><div class="fs-bar"><div class="fs-bar-mid"></div><div class="fs-bar-fill {{ 'pos' if r.cpi_i > 0 else 'neg' }}" style="width: {{ (r.cpi_i|abs) / 2 }}%;"></div></div><span>{{ '%+d'|format(r.cpi_i) }}</span></div></td>
                        <td><span class="fs-state {{ r.state|lower|replace(' ', '-') }}">{{ r.state }}{% if r.grade %} &middot; {{ r.grade }}{% endif %}</span></td>
                        <td>{{ '%+.1f'|format(r.imp) }}</td>
                        <td>{{ r.lean }}%</td>
                        <td style="color: #94a3b8;">{{ r.action }}</td>
                        {% else %}
                        <td colspan="5" style="color: #64748b;">warming up ({{ r.n }} of {{ flow.min_points }} updates)</td>
                        {% endif %}
                    </tr>
                    {% endfor %}
                </table>
            </div>
            <div class="fs-legend">
                <b>Stretch</b>: how loaded the crowd is. Red = crowd long (bearish pressure on the asset), green = crowd short (bullish). Needs at least {{ flow.threshold }} (adaptive) to count.<br>
                <b>FADE ZONE</b>: a stretched crowd whose flow has stalled or is slowing: the setup. <b>BUILDING</b>: crowd still piling in, wait. <b>UNWINDING</b>: crowd already leaving, late. <b>MIXED</b>: positioning and flow disagree.<br>
                A pair needs a stretched crowd on at least one leg and none stretched against the trade. <b>ACTIVE</b> = grade A, <b>FORMING</b> = grade B, <b>WATCH</b> = still building.<br>
                Experimental: this logic has not been validated against price. Forward-test it on a demo account and manage risk.
            </div>
            {% endif %}
        </div>

        <div class="panel" style="margin-top: 25px;">
            <h2>Session Sentiment Trend (Daily + Session Combined, resets each new session) &middot; USD pairs only</h2>
            <div class="chart-grid">
                {% for cur in ['EUR','GBP','USD','AUD','NZD','CAD','CHF','JPY','GOLD'] %}
                <div class="chart-box">
                    <div class="chart-label">{{ 'Gold' if cur == 'GOLD' else cur }}</div>
                    <div class="chart-canvas-wrap"><canvas id="chart-{{ cur }}"></canvas></div>
                </div>
                {% endfor %}
            </div>
        </div>
    </div>
    <script src="https://cdnjs.cloudflare.com/ajax/libs/Chart.js/4.4.0/chart.umd.min.js"></script>
    <script>
        (function() {
            function computeSlopeLine(values) {
                var n = values.length;
                if (n < 2) return values.slice();
                var sumX = 0, sumY = 0, sumXY = 0, sumXX = 0;
                for (var i = 0; i < n; i++) {
                    sumX += i;
                    sumY += values[i];
                    sumXY += i * values[i];
                    sumXX += i * i;
                }
                var denom = (n * sumXX - sumX * sumX);
                var slope = denom !== 0 ? (n * sumXY - sumX * sumY) / denom : 0;
                var intercept = (sumY - slope * sumX) / n;
                var fitted = [];
                for (var j = 0; j < n; j++) fitted.push(slope * j + intercept);
                return fitted;
            }

            var chartHistory = {{ chart_history | tojson }};
            var currencies = ['EUR','GBP','USD','AUD','NZD','CAD','CHF','JPY','GOLD'];
            currencies.forEach(function(cur) {
                var points = chartHistory[cur] || [];
                var canvas = document.getElementById('chart-' + cur);
                if (!canvas) return;
                var values = points.map(function(p) { return p.v; });
                var labels = points.map(function(p) { return p.t; });
                var slopeLine = computeSlopeLine(values);
                var isUpward = slopeLine.length >= 2 && slopeLine[slopeLine.length - 1] > slopeLine[0];
                var slopeColor = isUpward ? '#10b981' : '#ef4444';
                new Chart(canvas, {
                    type: 'line',
                    data: {
                        labels: labels,
                        datasets: [
                            {
                                data: labels.map(function() { return 0; }),
                                borderColor: 'rgba(255, 255, 255, 0.5)',
                                borderWidth: 1,
                                borderDash: [4, 4],
                                pointRadius: 0,
                                fill: false,
                                tension: 0
                            },
                            {
                                data: slopeLine,
                                borderColor: slopeColor,
                                borderWidth: 2,
                                pointRadius: 0,
                                fill: false,
                                tension: 0
                            }
                        ]
                    },
                    options: {
                        responsive: true,
                        maintainAspectRatio: false,
                        plugins: { legend: { display: false } },
                        scales: {
                            x: { display: false },
                            y: { grid: { color: '#1f2937' }, ticks: { color: '#64748b', font: { size: 9 } } }
                        }
                    }
                });
            });
        })();
    </script>
    <script>setInterval(function(){ location.reload(); }, 60000);</script>
</body>
</html>
"""

@app.route('/')
def index():
    try:
        chart_doc = load_db_document(chart_history_collection, "chart_state_doc")
        chart_data = chart_doc.get("points", {})
        matrix = process_sentiment_matrix()
        flow = build_flow_signals(chart_data, matrix.get("absolute_bias", []), True)
        return render_template_string(DASHBOARD_HTML, data=matrix, chart_history=chart_data, flow=flow)
    except Exception as e:
        return jsonify({"error": str(e)}), 500

@app.route('/force-scrape')
def force_scrape():
    """Debug route to manually trigger an immediate scrape from browser."""
    symbols = run_scrape_guarded()
    if symbols:
        return jsonify({
            "status": "success",
            "count": len(symbols),
            "symbols": list(symbols.keys()),
            "data": symbols
        })
    return jsonify({"status": "failed", "count": 0}), 500

@app.route('/health')
def health():
    """Lightweight status: also handy as an uptime-pinger target."""
    cached = load_db_document(cache_collection)
    last_epoch = cached.get("last_fetch_epoch")
    return jsonify({
        "status": "ok",
        "source_url": SOURCE_URL,
        "weekend_override": weekend_override_on(),
        "last_fetch_time_ny": cached.get("last_fetch_time"),
        "seconds_since_last_fetch": round(time.time() - last_epoch) if last_epoch else None,
        "scheduler_alive": bool(background_engine_thread and background_engine_thread.is_alive()),
        "diagnostics": scrape_status
    })

if WORKER_MODE:
    # Child-process entry point: scrape once, emit JSON on a marker line, exit.
    _result = fetch_fxssi_sentiment()
    print(RESULT_MARKER + json.dumps(_result), flush=True)
    sys.exit(0)

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=8080)
