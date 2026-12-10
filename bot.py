import asyncio
import base64
import gc
import html
import io
from html import escape as html_escape
import json
import os
import random
import re
import sqlite3
import threading
import time
from datetime import datetime, timezone, timedelta
from typing import Any, List, Optional
from urllib.parse import parse_qs, unquote, urljoin, urlparse

import aiohttp
from aiohttp import web
from yarl import URL
import psycopg2
from psycopg2.extras import execute_batch
from aiogram import Bot, Dispatcher, F, types
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.filters import Command
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import BufferedInputFile
from aiogram.utils.keyboard import InlineKeyboardBuilder

# ================= CẤU HÌNH HỆ THỐNG =================
BOT_TOKEN = os.environ.get("BOT_TOKEN", "THAY_BOT_TOKEN_CUA_BAN_VAO_DAY").strip()
ADMIN_ID = int(os.environ.get("ADMIN_ID", "123456789"))
PORT = int(os.environ.get("PORT", 8080))

RAW_DB_URL = os.environ.get(
    "DATABASE_URL",
    "postgresql://neondb_owner:npg_y5QB8OKIFDtb@ep-broad-firefly-ao27b30w-pooler.c-2.ap-southeast-1.aws.neon.tech/neondb?sslmode=require"
)
DATABASE_URL = re.sub(r"[&?]channel_binding=require", "", RAW_DB_URL).strip()
DB_FILE = "uid_monitor.db"

DEFAULT_INTERVAL = 2.0
PAGE_SIZE = 6

WEBSHARE_DOWNLOAD_URL = os.environ.get(
    "WEBSHARE_URL",
    "https://proxy.webshare.io/api/v2/proxy/list/download/"
    "emdncpnaliqyzgddzqwbxsrfnznhctzmpbfvcnhf/-/any/username/direct/-/?plan_id=14843862"
).strip()

MAX_URLS = 15
MAX_BATCH_ADD = 200
MAX_QUICK_CHECK = 1000
MAX_CONCURRENT_EXTRACT = 10
MAX_CONCURRENT_CHECK = 28
MAX_CONCURRENT_NAME = 4

uid_semaphore = asyncio.Semaphore(MAX_CONCURRENT_EXTRACT)
check_semaphore = asyncio.Semaphore(MAX_CONCURRENT_CHECK)
name_semaphore = asyncio.Semaphore(MAX_CONCURRENT_NAME)

FREE_PROXY_SOURCES = [
    "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=3500&country=all&ssl=yes&anonymity=all",
    "https://raw.githubusercontent.com/monosans/proxy-list/main/proxies/http.txt",
    "https://raw.githubusercontent.com/TheSpeedX/PROXY-List/master/http.txt",
]
# =====================================================

_bot_session = AiohttpSession(limit=50)
_bot_session.timeout = 30
bot = Bot(token=BOT_TOKEN, session=_bot_session)
dp = Dispatcher(storage=MemoryStorage())

USE_POSTGRES = DATABASE_URL.startswith(("postgres://", "postgresql://"))

scan_config = {
    "interval": DEFAULT_INTERVAL,
    "total_scans": 0,
    "last_latency_ms": 0,
    "last_scan_ts": time.time(),
    "start_time": time.time(),
    "public_mode": False,
    "use_proxy": True,
    "proxy_checking": False,
}

webshare_proxies: List[str] = []
live_proxies: List[str] = []

proxy_sources = {
    "api_urls": [WEBSHARE_DOWNLOAD_URL] if WEBSHARE_DOWNLOAD_URL else [],
    "manual_list": [],
    "dirty": False,
}
proxy_fail_counts = {}
unwatched_backup = {}
_name_fail_cooldown = {}
_proxy_rr_idx = 0

direct_ip_state = {
    "fail_count": 0,
    "cooldown_until": 0.0,
    "probing": False,
}

global_connector: Optional[aiohttp.TCPConnector] = None
http_session: Optional[aiohttp.ClientSession] = None
_webshare_sync_lock: Optional[asyncio.Lock] = None

async def get_global_connector() -> aiohttp.TCPConnector:
    global global_connector
    if global_connector is None or global_connector.closed:
        global_connector = aiohttp.TCPConnector(
            limit=100,
            limit_per_host=35,
            ttl_dns_cache=600,
            keepalive_timeout=30,
            enable_cleanup_closed=True,
            ssl=False
        )
    return global_connector

async def get_http_session() -> aiohttp.ClientSession:
    global http_session
    conn = await get_global_connector()
    if http_session is None or http_session.closed:
        http_session = aiohttp.ClientSession(
            connector=conn,
            connector_owner=False,
            cookie_jar=aiohttp.DummyCookieJar(),
            headers={"Connection": "keep-alive", "Accept-Encoding": "gzip, deflate"}
        )
    return http_session

async def safe_edit_text(
    message: types.Message,
    text: str,
    reply_markup=None,
    disable_web_page_preview: bool = True
):
    try:
        await message.edit_text(
            text,
            parse_mode="HTML",
            disable_web_page_preview=disable_web_page_preview,
            reply_markup=reply_markup
        )
    except Exception as e:
        err_low = str(e).lower()
        if "message is not modified" in err_low:
            return
        if "message is too long" in err_low:
            plain_text = re.sub(r"<[^>]+>", "", text)[:3900] + "\n..."
            try:
                await message.edit_text(
                    plain_text,
                    disable_web_page_preview=disable_web_page_preview,
                    reply_markup=reply_markup
                )
                return
            except Exception:
                text = plain_text
        try:
            await message.answer(
                text,
                parse_mode="HTML" if "message is too long" not in err_low else None,
                disable_web_page_preview=disable_web_page_preview,
                reply_markup=reply_markup
            )
        except Exception:
            pass

# ============================================================
# ĐỊNH DẠNG THỜI GIAN & TÍNH THỜI GIAN ĐỔI TRẠNG THÁI
# ============================================================

VN_TZ = timezone(timedelta(hours=7))

def get_now_full_str() -> str:
    return datetime.now(VN_TZ).strftime("%H:%M:%S - %d/%m/%Y")

def format_duration(seconds: int) -> str:
    if seconds <= 0:
        return "1s"
    days, rem = divmod(int(seconds), 86400)
    hours, rem = divmod(rem, 3600)
    minutes, secs = divmod(rem, 60)

    parts = []
    if days > 0:
        parts.append(f"{days}ng")
    if hours > 0:
        parts.append(f"{hours}g")
    if minutes > 0:
        parts.append(f"{minutes}p")
    if days == 0 and hours == 0 and secs > 0:
        parts.append(f"{secs}s")
    return " ".join(parts) if parts else f"{secs}s"

def parse_vn_time_str(raw_str: str) -> Optional[int]:
    if not raw_str:
        return None
    base_time = str(raw_str).split("|")[0].strip()
    try:
        dt = datetime.strptime(base_time, "%H:%M:%S - %d/%m/%Y").replace(tzinfo=VN_TZ)
        return int(dt.timestamp())
    except Exception:
        return None

def unpack_updated_info(updated_at: str, added_at: str) -> tuple[str, str]:
    if not updated_at:
        return added_at, "Chưa đổi TT"
    if "|" in updated_at:
        parts = [p.strip() for p in updated_at.split("|", 1)]
        return parts[0], parts[1]
    if updated_at != added_at:
        return updated_at, f"Đổi lúc {updated_at[:5]}"
    return added_at, "Chưa đổi TT"

# ============================================================
# TẦNG DATABASE TỐI ƯU NEON FREE (AUTO-SUSPEND) + RAM CACHE
# ============================================================

ram_cache = {
    "watched_uids": {},
    "authorized_users": {},
    "bot_users": {},
}

_db_lock = threading.Lock()
_cache_lock = threading.RLock()

def _pg_connect():
    return psycopg2.connect(
        DATABASE_URL,
        connect_timeout=10,
        keepalives=1,
        keepalives_idle=15,
        keepalives_interval=5,
        keepalives_count=3
    )

def db_execute(query: str, params: tuple = (), fetch: bool = False) -> List[tuple]:
    if USE_POSTGRES:
        pg_query = query.replace("?", "%s")
        last_err = None
        for _ in range(2):
            conn = None
            try:
                conn = _pg_connect()
                with conn:
                    with conn.cursor() as cur:
                        cur.execute("SET LOCAL statement_timeout = '10s'")
                        cur.execute(pg_query, params)
                        if fetch:
                            return cur.fetchall()
                return []
            except Exception as e:
                last_err = e
                time.sleep(0.3)
            finally:
                if conn:
                    try:
                        conn.close()
                    except Exception:
                        pass
        if last_err:
            print(f"[!] Lỗi PostgreSQL: {last_err}", flush=True)
        return []
    else:
        with _db_lock:
            with sqlite3.connect(DB_FILE, timeout=10) as conn:
                cur = conn.execute(query, params)
                rows = cur.fetchall() if fetch else []
                conn.commit()
                return rows

def db_execute_many(query: str, params_list: List[tuple]):
    if not params_list:
        return
    if USE_POSTGRES:
        pg_query = query.replace("?", "%s")
        for _ in range(2):
            conn = None
            try:
                conn = _pg_connect()
                with conn:
                    with conn.cursor() as cur:
                        cur.execute("SET LOCAL statement_timeout = '20s'")
                        execute_batch(cur, pg_query, params_list, page_size=100)
                return
            except Exception as e:
                print(f"[!] Lỗi batch PostgreSQL: {e}", flush=True)
                time.sleep(0.3)
            finally:
                if conn:
                    try:
                        conn.close()
                    except Exception:
                        pass
    else:
        with _db_lock:
            with sqlite3.connect(DB_FILE, timeout=10) as conn:
                conn.executemany(query, params_list)
                conn.commit()

def save_proxy_sources_to_db():
    try:
        api_val = "\n".join(list(proxy_sources["api_urls"]))
        man_val = "\n".join(list(proxy_sources["manual_list"]))
        db_execute_many("""
            INSERT INTO system_meta (meta_key, meta_value) VALUES (?, ?)
            ON CONFLICT (meta_key) DO UPDATE SET meta_value = EXCLUDED.meta_value
        """, [('proxy_api_urls', api_val), ('proxy_manual_list', man_val)])
        proxy_sources["dirty"] = False
    except Exception:
        pass

def load_proxy_sources_from_db():
    try:
        rows_api = db_execute("SELECT meta_value FROM system_meta WHERE meta_key = 'proxy_api_urls'", fetch=True)
        if rows_api and rows_api[0][0]:
            for u in rows_api[0][0].splitlines():
                u_clean = u.strip()
                if u_clean.startswith("https://") and u_clean not in proxy_sources["api_urls"]:
                    proxy_sources["api_urls"].append(u_clean)

        rows_man = db_execute("SELECT meta_value FROM system_meta WHERE meta_key = 'proxy_manual_list'", fetch=True)
        if rows_man and rows_man[0][0]:
            for p in rows_man[0][0].splitlines():
                p_clean = p.strip()
                if p_clean and p_clean not in proxy_sources["manual_list"]:
                    proxy_sources["manual_list"].append(p_clean)
    except Exception:
        pass

def init_db():
    now_str = get_now_full_str()
    now_ts = int(time.time())

    def _run_schema_and_load(exec_fn):
        exec_fn("""
            CREATE TABLE IF NOT EXISTS watched_uids (
                user_id BIGINT,
                uid TEXT,
                note TEXT,
                status TEXT,
                updated_at TEXT,
                created_ts BIGINT DEFAULT 0,
                price TEXT DEFAULT '0 đ',
                added_at TEXT DEFAULT '',
                fb_name TEXT DEFAULT 'None',
                PRIMARY KEY (user_id, uid)
            )
        """)
        if USE_POSTGRES:
            exec_fn("ALTER TABLE watched_uids ADD COLUMN IF NOT EXISTS fb_name TEXT DEFAULT 'None'")
        else:
            try:
                exec_fn("ALTER TABLE watched_uids ADD COLUMN fb_name TEXT DEFAULT 'None'")
            except Exception:
                pass

        exec_fn("""
            CREATE TABLE IF NOT EXISTS authorized_users (
                user_id BIGINT PRIMARY KEY,
                name TEXT,
                role TEXT,
                added_at TEXT
            )
        """)
        exec_fn("""
            CREATE TABLE IF NOT EXISTS bot_users (
                user_id BIGINT PRIMARY KEY,
                full_name TEXT,
                username TEXT,
                joined_at TEXT
            )
        """)
        exec_fn("""
            CREATE TABLE IF NOT EXISTS system_meta (
                meta_key TEXT PRIMARY KEY,
                meta_value TEXT
            )
        """)
        exec_fn("""
            INSERT INTO authorized_users (user_id, name, role, added_at)
            VALUES (?, ?, 'admin', ?)
            ON CONFLICT (user_id) DO NOTHING
        """, (ADMIN_ID, "Super Admin", now_str))
        exec_fn("""
            INSERT INTO bot_users (user_id, full_name, username, joined_at)
            VALUES (?, ?, '', ?)
            ON CONFLICT (user_id) DO NOTHING
        """, (ADMIN_ID, "Super Admin", now_str))

        watched_rows = exec_fn(
            "SELECT user_id, uid, fb_name, note, price, status, added_at, updated_at, created_ts FROM watched_uids",
            fetch=True
        )
        auth_rows = exec_fn("SELECT user_id, name, role, added_at FROM authorized_users", fetch=True)
        bot_user_rows = exec_fn("SELECT user_id, full_name, username, joined_at FROM bot_users", fetch=True)
        meta_rows = exec_fn(
            "SELECT meta_key, meta_value FROM system_meta WHERE meta_key IN ('proxy_api_urls', 'proxy_manual_list')",
            fetch=True
        )
        meta_dict = {k: v for k, v in meta_rows}

        with _cache_lock:
            for row in watched_rows:
                fb_name_val = str(row[2]).strip() if row[2] and str(row[2]).strip() else "None"
                added_str = row[6] if row[6] else row[7]
                updated_str = row[7] if row[7] else added_str
                ram_cache["watched_uids"][(int(row[0]), str(row[1]))] = (
                    int(row[0]), str(row[1]), fb_name_val, row[3], row[4], row[5], added_str, updated_str, int(row[8] or now_ts)
                )
            for row in auth_rows:
                ram_cache["authorized_users"][int(row[0])] = (int(row[0]), row[1], row[2], row[3])
            for row in bot_user_rows:
                ram_cache["bot_users"][int(row[0])] = (int(row[0]), row[1], row[2], row[3])

        if meta_dict.get("proxy_api_urls"):
            for u in meta_dict["proxy_api_urls"].splitlines():
                u_clean = u.strip()
                if u_clean.startswith("https://") and u_clean not in proxy_sources["api_urls"]:
                    proxy_sources["api_urls"].append(u_clean)
        if meta_dict.get("proxy_manual_list"):
            for p in meta_dict["proxy_manual_list"].splitlines():
                p_clean = p.strip()
                if p_clean and p_clean not in proxy_sources["manual_list"]:
                    proxy_sources["manual_list"].append(p_clean)

    if USE_POSTGRES:
        for attempt in range(3):
            conn = None
            try:
                conn = _pg_connect()
                with conn:
                    with conn.cursor() as cur:
                        cur.execute("SET LOCAL statement_timeout = '20s'")
                        def _pg_exec(q, p=(), fetch=False):
                            cur.execute(q.replace("?", "%s"), p)
                            return cur.fetchall() if fetch else []
                        _run_schema_and_load(_pg_exec)
                return
            except Exception as e:
                print(f"[!] Lỗi init_db PostgreSQL (lần {attempt + 1}/3): {e}", flush=True)
                time.sleep(1.5)
            finally:
                if conn:
                    try:
                        conn.close()
                    except Exception:
                        pass
    else:
        with _db_lock:
            with sqlite3.connect(DB_FILE, timeout=10) as conn:
                def _sq_exec(q, p=(), fetch=False):
                    cur = conn.execute(q, p)
                    return cur.fetchall() if fetch else []
                _run_schema_and_load(_sq_exec)
                conn.commit()

def register_bot_user(user: types.User):
    if not user:
        return
    uid = int(user.id)
    full_name = user.full_name or "User"
    username = f"@{user.username}" if user.username else ""

    with _cache_lock:
        existing = ram_cache["bot_users"].get(uid)
        if existing and existing[1] == full_name and existing[2] == username:
            return
        now_str = existing[3] if existing else get_now_full_str()
        ram_cache["bot_users"][uid] = (uid, full_name, username, now_str)

    db_execute("""
        INSERT INTO bot_users (user_id, full_name, username, joined_at)
        VALUES (?, ?, ?, ?)
        ON CONFLICT (user_id) DO UPDATE SET
            full_name = EXCLUDED.full_name,
            username = EXCLUDED.username
    """, (uid, full_name, username, now_str))

async def register_bot_user_fast(user: Optional[types.User]):
    if not user:
        return
    uid = int(user.id)
    full_name = user.full_name or "User"
    username = f"@{user.username}" if user.username else ""
    with _cache_lock:
        existing = ram_cache["bot_users"].get(uid)
        if existing and existing[1] == full_name and existing[2] == username:
            return
    await asyncio.to_thread(register_bot_user, user)

def get_all_broadcast_user_ids() -> List[int]:
    with _cache_lock:
        return list(
            set(ram_cache["bot_users"].keys())
            | set(ram_cache["authorized_users"].keys())
            | {k[0] for k in ram_cache["watched_uids"].keys()}
        )

def is_admin(user_id: int) -> bool:
    if int(user_id) == ADMIN_ID:
        return True
    with _cache_lock:
        u = ram_cache["authorized_users"].get(int(user_id))
    return bool(u and u[2] == "admin")

def is_authorized(user_id: int) -> bool:
    if scan_config["public_mode"] or int(user_id) == ADMIN_ID:
        return True
    with _cache_lock:
        return int(user_id) in ram_cache["authorized_users"]

def db_add_user(user_id: int, name: str, role: str = "user"):
    uid = int(user_id)
    now = get_now_full_str()
    with _cache_lock:
        ram_cache["authorized_users"][uid] = (uid, name, role, now)
    db_execute("""
        INSERT INTO authorized_users (user_id, name, role, added_at)
        VALUES (?, ?, ?, ?)
        ON CONFLICT (user_id) DO UPDATE SET
            name = EXCLUDED.name,
            role = EXCLUDED.role,
            added_at = EXCLUDED.added_at
    """, (uid, name, role, now))

def db_remove_user(user_id: int):
    uid = int(user_id)
    if uid == ADMIN_ID:
        return
    with _cache_lock:
        ram_cache["authorized_users"].pop(uid, None)
    db_execute("DELETE FROM authorized_users WHERE user_id = ?", (uid,))

def db_get_users():
    with _cache_lock:
        return list(ram_cache["authorized_users"].values())

def db_get_single_uid(user_id: int, uid: str) -> Optional[tuple]:
    with _cache_lock:
        return ram_cache["watched_uids"].get((int(user_id), str(uid)))

def db_add_uid(user_id: int, uid: str, note: str, price: str, status: str, fb_name: str = "None") -> str:
    u_id = int(user_id)
    uid_str = str(uid)
    now_str = get_now_full_str()
    now_ts = int(time.time())
    clean_note = note.strip() if note and note.strip() else "Không ghi chú"
    clean_price = price.strip() if price and price.strip() else "0 đ"
    clean_fb_name = fb_name.strip() if fb_name and fb_name.strip() else "None"

    with _cache_lock:
        existing = ram_cache["watched_uids"].get((u_id, uid_str))
        if existing:
            added_at = existing[6] if existing[6] else now_str
            created_ts = existing[8] if existing[8] else now_ts
            updated_at = existing[7] if (existing[5] == status and existing[7]) else now_str
            if (clean_fb_name == "None" or clean_fb_name.startswith("@")) and existing[2] and existing[2] != "None" and not str(existing[2]).startswith("@"):
                clean_fb_name = existing[2]
        else:
            added_at = now_str
            created_ts = now_ts
            updated_at = now_str

        ram_cache["watched_uids"][(u_id, uid_str)] = (
            u_id, uid_str, clean_fb_name, clean_note, clean_price, status, added_at, updated_at, created_ts
        )
    db_execute("""
        INSERT INTO watched_uids
        (user_id, uid, fb_name, note, price, status, added_at, updated_at, created_ts)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT (user_id, uid) DO UPDATE SET
            fb_name = EXCLUDED.fb_name,
            note = EXCLUDED.note,
            price = EXCLUDED.price,
            status = EXCLUDED.status,
            updated_at = EXCLUDED.updated_at
    """, (u_id, uid_str, clean_fb_name, clean_note, clean_price, status, added_at, updated_at, created_ts))
    return added_at

def db_add_uids_batch(user_id: int, entries: List[tuple[str, str, str, str, str]]) -> List[tuple[str, str, str, str, str, str]]:
    u_id = int(user_id)
    now_str = get_now_full_str()
    now_ts = int(time.time())
    db_params = []
    results = []

    with _cache_lock:
        for uid, fb_name, note, price, status in entries:
            uid_str = str(uid)
            clean_note = note.strip() if note and note.strip() else "Không ghi chú"
            clean_price = price.strip() if price and price.strip() else "0 đ"
            clean_fb_name = fb_name.strip() if fb_name and fb_name.strip() else "None"

            existing = ram_cache["watched_uids"].get((u_id, uid_str))
            if existing:
                added_at = existing[6] if existing[6] else now_str
                created_ts = existing[8] if existing[8] else now_ts
                updated_at = existing[7] if (existing[5] == status and existing[7]) else now_str
                if (clean_fb_name == "None" or clean_fb_name.startswith("@")) and existing[2] and existing[2] != "None" and not str(existing[2]).startswith("@"):
                    clean_fb_name = existing[2]
            else:
                added_at = now_str
                created_ts = now_ts
                updated_at = now_str

            ram_cache["watched_uids"][(u_id, uid_str)] = (
                u_id, uid_str, clean_fb_name, clean_note, clean_price, status, added_at, updated_at, created_ts
            )
            db_params.append((u_id, uid_str, clean_fb_name, clean_note, clean_price, status, added_at, updated_at, created_ts))
            results.append((uid_str, clean_fb_name, clean_note, clean_price, status, added_at))

    db_execute_many("""
        INSERT INTO watched_uids
        (user_id, uid, fb_name, note, price, status, added_at, updated_at, created_ts)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT (user_id, uid) DO UPDATE SET
            fb_name = EXCLUDED.fb_name,
            note = EXCLUDED.note,
            price = EXCLUDED.price,
            status = EXCLUDED.status,
            updated_at = EXCLUDED.updated_at
    """, db_params)
    return results

def db_bulk_update_fb_names(uid_to_name: dict):
    if not uid_to_name:
        return
    params_list = []
    with _cache_lock:
        for (u_id, uid_str), row in list(ram_cache["watched_uids"].items()):
            new_name = uid_to_name.get(uid_str)
            old_name = str(row[2] or "None").strip()
            if new_name and new_name != "None":
                if old_name == "None" or (old_name.startswith("@") and not new_name.startswith("@")):
                    ram_cache["watched_uids"][(u_id, uid_str)] = (
                        row[0], row[1], new_name, row[3], row[4], row[5], row[6], row[7], row[8]
                    )
                    params_list.append((new_name, u_id, uid_str))

    if params_list:
        db_execute_many("UPDATE watched_uids SET fb_name = ? WHERE user_id = ? AND uid = ?", params_list)

def db_remove_uid(user_id: int, uid: str) -> Optional[tuple]:
    u_id = int(user_id)
    uid_str = str(uid)
    with _cache_lock:
        removed = ram_cache["watched_uids"].pop((u_id, uid_str), None)
    db_execute("DELETE FROM watched_uids WHERE user_id = ? AND uid = ?", (u_id, uid_str))
    return removed

def db_clear_user_uids(user_id: int) -> int:
    u_id = int(user_id)
    with _cache_lock:
        keys_to_remove = [k for k in ram_cache["watched_uids"] if k[0] == u_id]
        for k in keys_to_remove:
            ram_cache["watched_uids"].pop(k, None)
    db_execute("DELETE FROM watched_uids WHERE user_id = ?", (u_id,))
    return len(keys_to_remove)

def db_get_user_uids(user_id: int):
    u_id = int(user_id)
    with _cache_lock:
        return [
            (r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8])
            for r in ram_cache["watched_uids"].values() if r[0] == u_id
        ]

def db_get_all_uids():
    with _cache_lock:
        return list(ram_cache["watched_uids"].values())

def db_update_status(user_id: int, uid: str, new_status: str, updated_record_str: str, fb_name: Optional[str] = None):
    u_id = int(user_id)
    uid_str = str(uid)
    with _cache_lock:
        old = ram_cache["watched_uids"].get((u_id, uid_str))
        final_name = fb_name if (fb_name and fb_name != "None") else (old[2] if old else "None")
        if old:
            ram_cache["watched_uids"][(u_id, uid_str)] = (
                old[0], old[1], final_name, old[3], old[4], new_status, old[6], updated_record_str, old[8]
            )
    db_execute("""
        UPDATE watched_uids SET status = ?, updated_at = ?, fb_name = ?
        WHERE user_id = ? AND uid = ?
    """, (new_status, updated_record_str, final_name, u_id, uid_str))

def db_update_statuses_batch(updates: List[tuple[int, str, str, str, Optional[str]]]):
    if not updates:
        return
    params_list = []
    with _cache_lock:
        for user_id, uid, new_status, updated_record_str, fb_name in updates:
            u_id = int(user_id)
            uid_str = str(uid)
            old = ram_cache["watched_uids"].get((u_id, uid_str))
            if not old:
                continue
            final_name = fb_name if (fb_name and fb_name != "None") else old[2]
            ram_cache["watched_uids"][(u_id, uid_str)] = (
                old[0], old[1], final_name, old[3], old[4], new_status, old[6], updated_record_str, old[8]
            )
            params_list.append((new_status, updated_record_str, final_name, u_id, uid_str))
    if params_list:
        db_execute_many("""
            UPDATE watched_uids SET status = ?, updated_at = ?, fb_name = ?
            WHERE user_id = ? AND uid = ?
        """, params_list)

# ============================================================
# XUẤT FILE BACKUP THỦ CÔNG CHO NGƯỜI DÙNG
# ============================================================

def build_backup_file_content(user_id: int, uid_rows: List[tuple]) -> bytes:
    now_str = get_now_full_str()
    now_ts = int(time.time())
    live_cnt = sum(1 for r in uid_rows if r[4] == "LIVE")
    die_cnt = len(uid_rows) - live_cnt

    lines = [
        "======================================================================",
        "             FILE BACKUP DANH SÁCH UID FACEBOOK THEO DÕI              ",
        "======================================================================",
        f"• Telegram User ID : {user_id}",
        f"• Thời gian xuất   : {now_str}",
        f"• Tổng số UID      : {len(uid_rows)} (LIVE: {live_cnt} | DIE: {die_cnt})",
        "======================================================================",
        "",
        "--- [PHẦN 1: CHI TIẾT TÊN FB, TRẠNG THÁI, GHI CHÚ & THỜI GIAN] ---",
    ]
    for idx, (uid, fb_name, note, price, status, added_at, updated_at, created_ts) in enumerate(uid_rows, 1):
        tracked_dur = format_duration(now_ts - int(created_ts or now_ts))
        changed_time, trans_info = unpack_updated_info(updated_at, added_at)
        lines.append(
            f"{idx:02d}. UID: {uid} | Tên FB: {fb_name} | TT: {status} | Ghi chú: {note} | Giá: {price} | "
            f"Thêm: {added_at} | Biến động: {trans_info} ({changed_time}) | Tổng canh: {tracked_dur}"
        )

    lines.extend([
        "",
        "--- [PHẦN 2: ĐỊNH DẠNG COPY NẠP LẠI NHANH VÀO BOT] ---",
        ""
    ])
    for uid, fb_name, note, price, *_ in uid_rows:
        lines.append(f"{uid} | {note} | {price}")

    return "\n".join(lines).encode("utf-8-sig")

# ============================================================
# HỆ THỐNG NẠP NHIỀU API PROXY + LỌC & ĐÁ PROXY DIE
# ============================================================

def evict_dead_proxy(bad_proxy: str):
    try:
        webshare_proxies.remove(bad_proxy)
    except ValueError:
        pass
    try:
        live_proxies.remove(bad_proxy)
    except ValueError:
        pass
    proxy_fail_counts.pop(bad_proxy, None)
    try:
        proxy_sources["manual_list"].remove(bad_proxy)
        proxy_sources["dirty"] = True
    except ValueError:
        pass

def mark_proxy_failure(bad_proxy: str, threshold: int = 5):
    if len(proxy_fail_counts) > 500:
        proxy_fail_counts.clear()
    cnt = proxy_fail_counts.get(bad_proxy, 0) + 1
    proxy_fail_counts[bad_proxy] = cnt
    pool = webshare_proxies if bad_proxy in webshare_proxies else live_proxies
    if cnt >= threshold and len(pool) > 3:
        evict_dead_proxy(bad_proxy)

def get_active_proxy_pool() -> List[str]:
    if webshare_proxies:
        return webshare_proxies
    return live_proxies

def pick_next_proxy(exclude: Optional[str] = None) -> Optional[str]:
    global _proxy_rr_idx
    pool = get_active_proxy_pool()
    if not pool:
        return None
    n = len(pool)
    for _ in range(min(n, 3)):
        px = pool[_proxy_rr_idx % n]
        _proxy_rr_idx = (_proxy_rr_idx + 1) % 1000000
        if px != exclude or n == 1:
            return px
    return pool[0]

def normalize_proxy_format(raw: str) -> Optional[str]:
    raw = raw.strip()
    if not raw:
        return None
    if raw.startswith(("http://", "https://")):
        return raw
    parts = raw.split(":")
    if len(parts) == 2 and parts[1].isdigit():
        return f"http://{parts[0]}:{parts[1]}"
    if len(parts) == 4 and parts[1].isdigit():
        ip, port, user, pw = parts
        return f"http://{user}:{pw}@{ip}:{port}"
    return None

async def test_single_proxy(session: aiohttp.ClientSession, proxy_url: str, sem: asyncio.Semaphore) -> Optional[str]:
    async with sem:
        try:
            async with session.get(
                "https://graph.facebook.com/4/picture?redirect=false",
                proxy=proxy_url,
                timeout=aiohttp.ClientTimeout(total=4.5, sock_connect=2.5, sock_read=3.0),
                ssl=False
            ) as resp:
                await resp.read()
                if resp.status in (200, 301, 302, 400):
                    return proxy_url
        except Exception:
            pass
    return None

async def fetch_webshare_proxies(verify_live: bool = True) -> dict:
    global _webshare_sync_lock
    if _webshare_sync_lock is None:
        _webshare_sync_lock = asyncio.Lock()

    async with _webshare_sync_lock:
        raw_candidates: List[str] = []
        seen_candidates = set()
        expired_apis: List[str] = []
        api_fetch_failed = False
        session = await get_http_session()

        for api_url in list(proxy_sources["api_urls"]):
            try:
                async with session.get(
                    api_url,
                    timeout=aiohttp.ClientTimeout(total=10, sock_connect=5.0, sock_read=8.0)
                ) as resp:
                    if resp.status == 200:
                        text = await resp.text()
                        for line in text.splitlines():
                            p = normalize_proxy_format(line)
                            if p and p not in seen_candidates:
                                seen_candidates.add(p)
                                raw_candidates.append(p)
                    elif resp.status in (401, 403, 404, 410):
                        expired_apis.append(api_url)
                    else:
                        api_fetch_failed = True
            except Exception as e:
                api_fetch_failed = True
                print(f"[!] Lỗi tải API Proxy: {e}", flush=True)

        db_changed = False
        for bad_api in expired_apis:
            if bad_api in proxy_sources["api_urls"] and len(proxy_sources["api_urls"]) > 1:
                proxy_sources["api_urls"].remove(bad_api)
                db_changed = True

        for mp in list(proxy_sources["manual_list"]):
            if mp not in seen_candidates:
                seen_candidates.add(mp)
                raw_candidates.append(mp)

        if not raw_candidates and api_fetch_failed and webshare_proxies:
            return {
                "total_tested": 0,
                "alive": len(webshare_proxies),
                "dead_removed": 0,
            }

        if verify_live and raw_candidates:
            sem = asyncio.Semaphore(25)
            results = await asyncio.gather(
                *(test_single_proxy(session, p, sem) for p in raw_candidates),
                return_exceptions=True
            )
            alive_list = [r for r in results if isinstance(r, str)]
        else:
            alive_list = raw_candidates

        if verify_live:
            alive_set = set(alive_list)
            old_man_len = len(proxy_sources["manual_list"])
            proxy_sources["manual_list"] = [p for p in proxy_sources["manual_list"] if p in alive_set]
            if len(proxy_sources["manual_list"]) != old_man_len:
                db_changed = True

        if db_changed or proxy_sources.get("dirty"):
            await asyncio.to_thread(save_proxy_sources_to_db)

        webshare_proxies[:] = alive_list
        proxy_fail_counts.clear()

        return {
            "total_tested": len(raw_candidates),
            "alive": len(alive_list),
            "dead_removed": len(raw_candidates) - len(alive_list),
        }

async def fetch_and_filter_free_proxies(max_test: int = 250) -> int:
    if scan_config["proxy_checking"]:
        return len(live_proxies)
    scan_config["proxy_checking"] = True
    raw_candidates = set()
    session = await get_http_session()

    try:
        for src in FREE_PROXY_SOURCES:
            try:
                async with session.get(
                    src,
                    timeout=aiohttp.ClientTimeout(total=6, sock_connect=3.0, sock_read=5.0)
                ) as resp:
                    if resp.status == 200:
                        text = await resp.text()
                        for line in text.splitlines():
                            p = normalize_proxy_format(line)
                            if p:
                                raw_candidates.add(p)
            except Exception:
                pass

        candidates_list = list(raw_candidates)
        random.shuffle(candidates_list)
        candidates_list = candidates_list[:max_test]

        sem = asyncio.Semaphore(30)
        results = await asyncio.gather(
            *(test_single_proxy(session, p, sem) for p in candidates_list),
            return_exceptions=True
        )
        for w in [r for r in results if isinstance(r, str)]:
            if w not in live_proxies:
                live_proxies.append(w)
        if len(live_proxies) > 100:
            del live_proxies[:-100]
    finally:
        scan_config["proxy_checking"] = False
        gc.collect()

    return len(live_proxies)

def mask_proxy_display(proxy_url: str) -> str:
    try:
        parsed = urlparse(proxy_url)
        if parsed.username:
            return f"{parsed.hostname}:{parsed.port} ({parsed.username})"
        return f"{parsed.hostname}:{parsed.port}"
    except Exception:
        return proxy_url

# ============================================================
# LÕI BÓC TÁCH UID + TÊN FB (ISOLATED COOKIE JAR + MULTI-PROXY RACE)
# ============================================================

CRAWLER_HEADERS = {
    "User-Agent": "facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)",
    "Accept": "*/*",
    "Accept-Language": "vi-VN,vi;q=0.9,en-US;q=0.8,en;q=0.7",
}

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
    "Accept-Language": "vi-VN,vi;q=0.9,en-US;q=0.8,en;q=0.7",
    "Cache-Control": "no-cache",
    "Pragma": "no-cache",
    "Sec-Ch-Ua": '"Google Chrome";v="131", "Chromium";v="131", "Not_A Brand";v="24"',
    "Sec-Ch-Ua-Mobile": "?0",
    "Sec-Ch-Ua-Platform": '"Windows"',
    "Sec-Fetch-Dest": "document",
    "Sec-Fetch-Mode": "navigate",
    "Sec-Fetch-Site": "none",
    "Sec-Fetch-User": "?1",
    "Upgrade-Insecure-Requests": "1",
}

RESERVED_FB_PATHS = {
    "login", "login.php", "profile.php", "people", "groups", "watch", "reel", "reels",
    "share", "stories", "checkpoint", "recover", "help", "privacy", "policies",
    "pages", "events", "marketplace", "gaming", "friends", "home.php", "index.php",
    "sharer", "sharer.php", "dialog", "plugins", "l.php", "flx", "r.php", "reg",
}

INVALID_FB_TITLES = {
    "facebook",
    "facebook - log in or sign up",
    "facebook – log in or sign up",
    "facebook - đăng nhập hoặc đăng ký",
    "facebook – đăng nhập hoặc đăng ký",
    "log in or sign up to view",
    "log in or sign up",
    "log into facebook",
    "log in to facebook",
    "đăng nhập hoặc đăng ký để xem",
    "đăng nhập hoặc đăng ký",
    "đăng nhập facebook",
    "bạn tạm thời bị chặn",
    "you’re temporarily blocked",
    "you're temporarily blocked",
    "content not found",
    "không tìm thấy nội dung",
    "trang này không hiển thị",
    "nội dung này hiện không hiển thị",
    "this content isn't available right now",
    "this content isn’t available right now",
    "page not found",
    "không tìm thấy trang",
    "error",
    "lỗi",
    "watch",
    "redirecting...",
    "đang chuyển hướng...",
}

RE_OG_TITLE_1 = re.compile(
    r'<meta[^>]+(?:property|name)=["\'](?:og:title|twitter:title|og:image:alt)["\'][^>]+content=["\']([^"\']+)["\']',
    re.I
)
RE_OG_TITLE_2 = re.compile(
    r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+(?:property|name)=["\'](?:og:title|twitter:title|og:image:alt)["\']',
    re.I
)
RE_META_DESC_1 = re.compile(
    r'<meta[^>]+(?:property|name)=["\'](?:og:description|description)["\'][^>]+content=["\']([^"\']+)["\']',
    re.I
)
RE_META_DESC_2 = re.compile(
    r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+(?:property|name)=["\'](?:og:description|description)["\']',
    re.I
)
RE_DESC_PROFILE_NAME = re.compile(
    r'^(.+?)\s+(?:is on Facebook|đang ở trên Facebook|đã tham gia Facebook)\b',
    re.I
)
RE_JSON_META_TITLE = re.compile(r'"meta"\s*:\s*\{\s*"title"\s*:\s*"((?:\\.|[^"\\])+)"', re.I)
RE_JSON_PAGE_TITLE = re.compile(r'"pageTitle"\s*:\s*"((?:\\.|[^"\\])+)"', re.I)
RE_TITLE_TAG = re.compile(r"<title[^>]*>(.*?)</title>", re.I | re.S)
RE_CLEAN_FB_SUFFIX = re.compile(r"\s*[\|\-–—]\s*Facebook.*$", re.I)
RE_CLEAN_NOTIF_PREFIX = re.compile(r"^\(\d+\)\s*")
RE_MOJIBAKE_HANGUL = re.compile(r"[\uac00-\ud7af]")

RE_META_URLS = [
    re.compile(r'<meta[^>]+property=["\']og:url["\'][^>]+content=["\']([^"\']+)["\']', re.I),
    re.compile(r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:url["\']', re.I),
    re.compile(r'<link[^>]+rel=["\']canonical["\'][^>]+href=["\']([^"\']+)["\']', re.I),
]

RE_FB_URI_SCHEME = re.compile(
    r'fb:\\?/\\?/(?:profile|page|group)\\?/(?:\?id=)?(\d{4,})', re.I
)
RE_JSON_PROFILE_IDS = re.compile(
    r'"(?:userID|actorID|profile_id|entity_id|pageID|delegate_page_id|owning_profile_id|target_id|groupID)"\s*:\s*"?(\d{4,})"?',
    re.I
)
RE_JSON_POST_IDS = re.compile(
    r'"(?:post_id|subscription_target_id|share_fbid|mf_story_key|top_level_post_id|tl_objid|story_fbid|throwback_story_fbid)"\s*:\s*"?(\d{4,})"?',
    re.I
)

def normalize_url(url: Any) -> str:
    url = str(url or "").strip()
    if not url:
        return ""
    if not url.startswith(("http://", "https://")):
        url = "https://" + url
    return url

def is_facebook_url(url: str) -> bool:
    try:
        host = urlparse(url).netloc.lower().split(":")[0]
        return any(host == d or host.endswith("." + d) for d in ("facebook.com", "fb.com", "fb.watch"))
    except Exception:
        return False

def extract_urls(text: str) -> List[str]:
    if not text:
        return []
    matches = list(re.finditer(r"https?://", text, flags=re.IGNORECASE))
    urls: List[str] = []
    for index, match in enumerate(matches):
        start = match.start()
        end = matches[index + 1].start() if index + 1 < len(matches) else len(text)
        chunk = text[start:end].strip().rstrip(".,!?;:)]}>\"'")
        for part in re.split(r"\s+", chunk):
            part = part.strip().rstrip(".,!?;:)]}>\"'")
            if part and is_facebook_url(part) and part not in urls:
                urls.append(part)
    return urls

def clean_extracted_fb_name(raw_name: str, reject_mojibake: bool = False) -> str:
    if not raw_name:
        return ""
    name = html.unescape(raw_name).strip().strip("\u200b\u200e\u200f")
    name = RE_CLEAN_FB_SUFFIX.sub("", name).strip()
    name = RE_CLEAN_NOTIF_PREFIX.sub("", name).strip()
    low = name.lower()
    if not name or name.isdigit() or low in INVALID_FB_TITLES or "facebook" in low:
        return ""
    if any(bad in low for bad in ("đăng nhập", "log in", "bị chặn", "checkpoint", "not available", "không hiển thị", "không tìm thấy")):
        return ""
    if reject_mojibake and RE_MOJIBAKE_HANGUL.search(name):
        return ""
    return name

def unwrap_redirect_target_url(url_str: str) -> Optional[str]:
    if not url_str:
        return None
    try:
        parsed = urlparse(url_str)
        qs = parse_qs(parsed.query)
        for param in ("next", "u", "href"):
            if param in qs and qs[param]:
                inner = unquote(qs[param][0]).strip()
                if inner and is_facebook_url(inner):
                    return inner
    except Exception:
        pass
    return None

def extract_name_from_people_url(url_str: str) -> str:
    if not url_str:
        return ""
    try:
        unwrapped = unwrap_redirect_target_url(url_str)
        target_u = unwrapped if unwrapped else url_str
        path = unquote(unquote(urlparse(target_u).path)).strip("/")
        parts = [p for p in path.split("/") if p]
        if len(parts) >= 2 and parts[0].lower() == "people":
            raw_name = parts[1].replace("-", " ").replace(".", " ").strip()
            if raw_name and not raw_name.isdigit() and not raw_name.lower().startswith("pfbid"):
                return clean_extracted_fb_name(raw_name)
    except Exception:
        pass
    return ""

def extract_username_slug(url_str: str) -> str:
    if not url_str:
        return ""
    try:
        unwrapped = unwrap_redirect_target_url(url_str)
        target_u = unwrapped if unwrapped else url_str
        path = unquote(urlparse(target_u).path).strip("/")
        parts = [p for p in path.split("/") if p]
        if len(parts) == 1:
            cand = parts[0].strip()
            if (
                cand
                and cand.lower() not in RESERVED_FB_PATHS
                and not cand.isdigit()
                and not cand.lower().startswith("pfbid")
            ):
                return cand
    except Exception:
        pass
    return ""

def extract_username_fallback(url_str: str) -> str:
    slug = extract_username_slug(url_str)
    return f"@{slug}" if slug else ""

def extract_username_url(html_text: str, urls: Optional[List[str]] = None) -> str:
    candidates = list(urls or [])
    if html_text:
        for pat in RE_META_URLS:
            m = pat.search(html_text)
            if m:
                candidates.append(html.unescape(m.group(1)).strip())
    for u in candidates:
        slug = extract_username_slug(u)
        if slug:
            return f"https://www.facebook.com/{slug}"
    return ""

def extract_name_from_json_by_uid(html_text: str, target_uid: str) -> str:
    if not html_text or not target_uid or not target_uid.isdigit():
        return ""
    uid_esc = re.escape(target_uid)
    patterns = [
        re.compile(rf'"(?:id|userID|profile_id|entity_id)"\s*:\s*"{uid_esc}"[^{{}}]{{0,260}}"name"\s*:\s*"((?:\\.|[^"\\])+)"'),
        re.compile(rf'"name"\s*:\s*"((?:\\.|[^"\\])+)"[^{{}}]{{0,260}}"(?:id|userID|profile_id|entity_id)"\s*:\s*"{uid_esc}"'),
    ]
    for pat in patterns:
        for m in pat.finditer(html_text):
            raw_j = m.group(1)
            try:
                decoded = json.loads(f'"{raw_j}"')
            except Exception:
                decoded = raw_j
            name = clean_extracted_fb_name(decoded)
            if name and len(name) <= 80:
                return name
    return ""

def parse_fb_name_from_html_and_url(
    html_text: str,
    final_url: str = "",
    history_urls: Optional[List[str]] = None,
    allow_username_fallback: bool = True,
    target_uid: str = ""
) -> str:
    if html_text:
        for m in RE_OG_TITLE_1.finditer(html_text):
            name = clean_extracted_fb_name(m.group(1))
            if name:
                return name
        for m in RE_OG_TITLE_2.finditer(html_text):
            name = clean_extracted_fb_name(m.group(1))
            if name:
                return name

        for pat_desc in (RE_META_DESC_1, RE_META_DESC_2):
            for m in pat_desc.finditer(html_text):
                desc_text = html.unescape(m.group(1)).strip()
                dm = RE_DESC_PROFILE_NAME.search(desc_text)
                if dm:
                    name = clean_extracted_fb_name(dm.group(1))
                    if name and len(name) <= 80:
                        return name

        for pat_json in (RE_JSON_META_TITLE, RE_JSON_PAGE_TITLE):
            j_m = pat_json.search(html_text)
            if j_m:
                raw_j = j_m.group(1)
                try:
                    decoded_j = json.loads(f'"{raw_j}"')
                except Exception:
                    decoded_j = raw_j
                name = clean_extracted_fb_name(decoded_j)
                if name:
                    return name

        if target_uid:
            uid_name = extract_name_from_json_by_uid(html_text, target_uid)
            if uid_name:
                return uid_name

        for pat in RE_META_URLS:
            u_m = pat.search(html_text)
            if u_m:
                name = extract_name_from_people_url(html.unescape(u_m.group(1)).strip())
                if name:
                    return name

    all_urls = ([final_url] if final_url else []) + (history_urls or [])
    for u in all_urls:
        name = extract_name_from_people_url(u)
        if name:
            return name

    if html_text:
        t_m = RE_TITLE_TAG.search(html_text)
        if t_m:
            name = clean_extracted_fb_name(t_m.group(1), reject_mojibake=True)
            if name:
                return name

    if allow_username_fallback:
        for u in all_urls:
            uname = extract_username_fallback(u)
            if uname:
                return uname

    return ""

def _build_yarl_url(url_str: str) -> URL:
    if "%" in url_str:
        try:
            return URL(url_str, encoded=True)
        except ValueError:
            pass
    return URL(url_str)

async def read_stream_smart(
    resp: aiohttp.ClientResponse,
    max_bytes: int = 327680,
    only_need_name: bool = False,
    target_uid: str = ""
) -> str:
    buf = bytearray()
    head_checked = False
    try:
        async for chunk in resp.content.iter_chunked(16384):
            if not chunk:
                break
            buf.extend(chunk)
            if not head_checked and b"</head>" in buf:
                head_checked = True
                head_text = buf.decode("utf-8", errors="ignore")
                found_name = parse_fb_name_from_html_and_url(
                    head_text, allow_username_fallback=False, target_uid=target_uid
                )
                if only_need_name and found_name:
                    return head_text
                if not only_need_name and found_name:
                    has_uid = (b"fb://profile/" in buf or b"fb://page/" in buf or b'"userID"' in buf)
                    if has_uid:
                        return head_text
            if len(buf) >= max_bytes:
                break
    except Exception:
        pass
    return buf.decode("utf-8", errors="ignore") if buf else ""

async def fetch_isolated_fb_page(
    start_url: str,
    req_headers: dict,
    proxy: Optional[str] = None,
    only_need_name: bool = False,
    target_uid: str = ""
) -> tuple[str, str, List[str]]:
    conn = await get_global_connector()
    cookie_jar = aiohttp.CookieJar(unsafe=True)
    try:
        current_url = _build_yarl_url(start_url)
    except Exception:
        return "", start_url, []
    final_url_str = str(current_url)
    history_urls: List[str] = []
    html_text = ""

    async def _run_redirects():
        nonlocal current_url, final_url_str, html_text
        async with aiohttp.ClientSession(
            connector=conn,
            connector_owner=False,
            cookie_jar=cookie_jar
        ) as temp_session:
            for _ in range(7):
                try:
                    async with temp_session.get(
                        current_url,
                        headers=req_headers,
                        proxy=proxy,
                        allow_redirects=False,
                        timeout=aiohttp.ClientTimeout(total=6.0, connect=3.0, sock_connect=3.0, sock_read=4.0),
                        ssl=False
                    ) as resp:
                        if resp.status == 407 and proxy:
                            evict_dead_proxy(proxy)
                            break

                        if resp.status in (301, 302, 303, 307, 308):
                            loc = resp.headers.get("Location", "")
                            if not loc:
                                break
                            history_urls.append(str(current_url))
                            next_full = urljoin(str(current_url), loc)
                            history_urls.append(next_full)
                            final_url_str = next_full

                            if only_need_name and extract_name_from_people_url(next_full):
                                return

                            next_path = urlparse(next_full).path.lower()
                            if "/login" in next_path or "/checkpoint" in next_path:
                                return

                            current_url = _build_yarl_url(next_full)
                            continue

                        if resp.status < 500:
                            html_text = await read_stream_smart(
                                resp,
                                max_bytes=196608 if only_need_name else 262144,
                                only_need_name=only_need_name,
                                target_uid=target_uid
                            )
                        break
                except asyncio.CancelledError:
                    raise
                except Exception:
                    break

    try:
        await asyncio.wait_for(_run_redirects(), timeout=13.0)
    except (asyncio.TimeoutError, Exception):
        pass

    return html_text, final_url_str, history_urls

async def fetch_fb_name_async(session: aiohttp.ClientSession, uid: str, hint_url: str = "") -> str:
    uid = str(uid).strip()
    url_profile = f"https://www.facebook.com/profile.php?id={uid}"
    url_direct = f"https://www.facebook.com/{uid}"
    fallback_username = ""
    discovered_username_url = extract_username_url("", [hint_url]) if hint_url else ""

    def _inspect_result(res_tuple) -> str:
        nonlocal fallback_username, discovered_username_url
        if not isinstance(res_tuple, tuple):
            return ""
        h_text, f_url, h_urls = res_tuple
        real = parse_fb_name_from_html_and_url(
            h_text, f_url, h_urls, allow_username_fallback=False, target_uid=uid
        )
        if real:
            return real
        if not discovered_username_url:
            u_url = extract_username_url(h_text, [f_url] + (h_urls or []))
            if u_url:
                discovered_username_url = u_url
        if not fallback_username:
            fb_u = parse_fb_name_from_html_and_url(
                h_text, f_url, h_urls, allow_username_fallback=True, target_uid=uid
            )
            if fb_u:
                fallback_username = fb_u
        return ""

    async def _race_tasks(coros) -> str:
        tasks = [asyncio.create_task(c) for c in coros]
        pending = set(tasks)
        try:
            while pending:
                done, pending = await asyncio.wait(pending, return_when=asyncio.FIRST_COMPLETED)
                for t in done:
                    if t.cancelled() or t.exception() is not None:
                        continue
                    found = _inspect_result(t.result())
                    if found:
                        return found
        finally:
            for t in pending:
                t.cancel()
            if pending:
                await asyncio.gather(*pending, return_exceptions=True)
        return ""

    async with name_semaphore:
        initial_username_url = discovered_username_url
        if initial_username_url:
            t1_coros = [
                fetch_isolated_fb_page(initial_username_url, HEADERS, proxy=None, only_need_name=True, target_uid=uid),
                fetch_isolated_fb_page(initial_username_url, CRAWLER_HEADERS, proxy=None, only_need_name=True, target_uid=uid),
            ]
        else:
            t1_coros = [
                fetch_isolated_fb_page(url_profile, HEADERS, proxy=None, only_need_name=True, target_uid=uid),
                fetch_isolated_fb_page(url_direct, CRAWLER_HEADERS, proxy=None, only_need_name=True, target_uid=uid),
            ]

        found = await _race_tasks(t1_coros)
        if found:
            return found

        if discovered_username_url and discovered_username_url != initial_username_url:
            found = await _race_tasks([
                fetch_isolated_fb_page(discovered_username_url, HEADERS, proxy=None, only_need_name=True, target_uid=uid),
                fetch_isolated_fb_page(discovered_username_url, CRAWLER_HEADERS, proxy=None, only_need_name=True, target_uid=uid),
            ])
            if found:
                return found

        if scan_config.get("use_proxy"):
            pool = webshare_proxies if webshare_proxies else live_proxies
            if pool:
                chosen_proxies = random.sample(pool, min(3, len(pool)))
                target_for_proxy = discovered_username_url if discovered_username_url else url_profile
                t2_coros = []
                for idx, px in enumerate(chosen_proxies):
                    if idx == 0:
                        t2_coros.append(fetch_isolated_fb_page(target_for_proxy, HEADERS, proxy=px, only_need_name=True, target_uid=uid))
                    elif idx == 1:
                        alt_u = target_for_proxy if discovered_username_url else url_direct
                        t2_coros.append(fetch_isolated_fb_page(alt_u, HEADERS, proxy=px, only_need_name=True, target_uid=uid))
                    else:
                        t2_coros.append(fetch_isolated_fb_page(discovered_username_url or url_direct, CRAWLER_HEADERS, proxy=px, only_need_name=True, target_uid=uid))

                found = await _race_tasks(t2_coros)
                if found:
                    return found

                if discovered_username_url and target_for_proxy != discovered_username_url:
                    px_extra = random.sample(pool, min(2, len(pool)))
                    found = await _race_tasks([
                        fetch_isolated_fb_page(discovered_username_url, HEADERS, proxy=px, only_need_name=True, target_uid=uid)
                        for px in px_extra
                    ])
                    if found:
                        return found

    return fallback_username if fallback_username else "None"

def extract_uid_from_url_pattern(url_str: str) -> Optional[str]:
    if not url_str:
        return None
    try:
        parsed = urlparse(url_str)
        qs = parse_qs(parsed.query)
        for redirect_param in ("next", "u", "href"):
            if redirect_param in qs and qs[redirect_param]:
                nested = extract_uid_from_url_pattern(unquote(qs[redirect_param][0]))
                if nested:
                    return nested
        if "id" in qs and qs["id"] and qs["id"][0].isdigit():
            return qs["id"][0]

        path = unquote(parsed.path).strip("/")
        if not path:
            return None
        parts = [p for p in path.split("/") if p]
        if len(parts) == 1 and parts[0].isdigit() and len(parts[0]) >= 6:
            return parts[0]
        if len(parts) >= 2 and parts[0].lower() == "people" and parts[-1].isdigit():
            return parts[-1]
        if len(parts) >= 2 and parts[0].lower() == "groups" and parts[1].isdigit():
            return parts[1]
        for p in parts:
            if p.isdigit() and len(p) >= 9 and p.startswith(("1000", "615", "100", "10")):
                return p
    except Exception:
        pass
    return None

def extract_story_id_from_url(fb_url: str) -> Optional[str]:
    try:
        query = parse_qs(urlparse(fb_url).query)
        if "next" in query and query["next"]:
            fb_url = unquote(query["next"][0])
        path_parts = urlparse(fb_url).path.strip("/").split("/")
        if len(path_parts) >= 3 and path_parts[0].lower() == "stories":
            encoded = path_parts[2]
            padded = encoded + ("=" * (-len(encoded) % 4))
            decoded = base64.b64decode(padded).decode("utf-8", errors="ignore")
            cand = decoded.split(":")[-1].strip()
            if cand.isdigit():
                return cand
    except Exception:
        pass
    return None

def parse_uid_from_html_fast(html_text: str, source_url: str, final_url: str = "") -> Optional[str]:
    if not html_text:
        return None

    for pat in RE_META_URLS:
        m = pat.search(html_text)
        if m:
            meta_url = html.unescape(m.group(1)).strip()
            u_from_meta = extract_uid_from_url_pattern(meta_url)
            if u_from_meta:
                return u_from_meta

    m_uri = RE_FB_URI_SCHEME.search(html_text)
    if m_uri:
        return m_uri.group(1)

    m_prof = RE_JSON_PROFILE_IDS.search(html_text)
    if m_prof:
        return m_prof.group(1)

    st_id = extract_story_id_from_url(final_url or source_url)
    if st_id:
        return st_id

    m_post = RE_JSON_POST_IDS.search(html_text)
    if m_post:
        return m_post.group(1)

    return None

async def async_fb_fetch(url: str, req_headers: dict) -> tuple[str, str, List[str]]:
    try:
        html_text, final_url, history_urls = await fetch_isolated_fb_page(
            url, req_headers, proxy=None, only_need_name=False
        )
        is_empty_shell = ('"title":null' in html_text and "og:title" not in html_text and "fb://" not in html_text)
        is_login_wall = ("login" in final_url.lower()) or ('id="login_form"' in html_text and "og:title" not in html_text)
        has_useful_redirect = any(
            extract_name_from_people_url(u) or extract_uid_from_url_pattern(u)
            for u in ([final_url] + history_urls)
        )
        if (html_text and not is_login_wall and not is_empty_shell) or has_useful_redirect:
            return html_text, final_url, history_urls
    except Exception:
        html_text, final_url, history_urls = "", url, []

    if scan_config.get("use_proxy"):
        pool = webshare_proxies if webshare_proxies else live_proxies
        if pool:
            chosen_proxies = random.sample(pool, min(3, len(pool)))
            task_to_px = {
                asyncio.create_task(
                    fetch_isolated_fb_page(url, req_headers, proxy=px, only_need_name=False)
                ): px
                for px in chosen_proxies
            }
            pending = set(task_to_px.keys())
            try:
                while pending:
                    done, pending = await asyncio.wait(pending, return_when=asyncio.FIRST_COMPLETED)
                    for task in done:
                        px = task_to_px[task]
                        if task.cancelled() or task.exception() is not None:
                            mark_proxy_failure(px)
                            continue
                        res = task.result()
                        if isinstance(res, tuple):
                            px_html, px_final, px_hist = res
                            if px_html or len(px_hist) > len(history_urls):
                                proxy_fail_counts[px] = 0
                                return px_html, px_final, px_hist
                            mark_proxy_failure(px)
            finally:
                for t in pending:
                    t.cancel()
                if pending:
                    await asyncio.gather(*pending, return_exceptions=True)

    return html_text, final_url, history_urls

def _pick_resolved_hint_url(source_url: str, html_text: str, candidate_urls: List[str]) -> str:
    u_name_url = extract_username_url(html_text, candidate_urls)
    if u_name_url:
        return u_name_url
    for cand_u in candidate_urls:
        unwrapped = unwrap_redirect_target_url(cand_u)
        if unwrapped and "/share/" not in unwrapped.lower() and "/login" not in urlparse(unwrapped).path.lower():
            return unwrapped
        if cand_u and "/share/" not in cand_u.lower() and "/login" not in urlparse(cand_u).path.lower() and is_facebook_url(cand_u):
            return cand_u
    return source_url

async def get_uid_async(url: str) -> dict:
    started = time.perf_counter()
    raw_clean = str(url or "").strip()

    if raw_clean.isdigit():
        return {
            "url": raw_clean,
            "uid": raw_clean,
            "fb_name": None,
            "resolved_url": "",
            "success": True,
            "source": "uid_direct",
            "time": round(time.perf_counter() - started, 3),
        }

    url = normalize_url(raw_clean)
    if not url or not is_facebook_url(url):
        return {
            "url": raw_clean,
            "uid": None,
            "fb_name": None,
            "resolved_url": "",
            "success": False,
            "error": "Không phải URL/UID FB hợp lệ",
            "time": round(time.perf_counter() - started, 3),
        }

    is_share_link = "/share/" in url.lower()

    if not is_share_link:
        direct_uid = extract_uid_from_url_pattern(url)
        if direct_uid:
            url_name = parse_fb_name_from_html_and_url("", url, allow_username_fallback=False, target_uid=direct_uid)
            return {
                "url": url,
                "uid": direct_uid,
                "fb_name": url_name if url_name else None,
                "resolved_url": url,
                "success": True,
                "source": "url_pattern",
                "time": round(time.perf_counter() - started, 3),
            }

    async with uid_semaphore:
        html_1, final_url_1, history_1 = await async_fb_fetch(url, CRAWLER_HEADERS)
        candidate_urls = [final_url_1] + history_1
        resolved_hint = _pick_resolved_hint_url(url, html_1, candidate_urls)

        for cand_u in candidate_urls:
            redirect_uid = extract_uid_from_url_pattern(cand_u)
            if redirect_uid:
                extracted_name = parse_fb_name_from_html_and_url(
                    html_1, final_url_1, history_1, allow_username_fallback=False, target_uid=redirect_uid
                )
                return {
                    "url": url,
                    "uid": redirect_uid,
                    "fb_name": extracted_name if extracted_name else None,
                    "resolved_url": resolved_hint,
                    "success": True,
                    "source": "redirect_url",
                    "time": round(time.perf_counter() - started, 3),
                }

        uid_1 = parse_uid_from_html_fast(html_1, url, final_url_1)
        if uid_1:
            extracted_name = parse_fb_name_from_html_and_url(
                html_1, final_url_1, history_1, allow_username_fallback=False, target_uid=uid_1
            )
            return {
                "url": url,
                "uid": uid_1,
                "fb_name": extracted_name if extracted_name else None,
                "resolved_url": resolved_hint,
                "success": True,
                "source": "crawler_fast",
                "time": round(time.perf_counter() - started, 3),
            }

        resolved_target_url = resolved_hint if resolved_hint else url
        if resolved_target_url == url and html_1:
            for pat in RE_META_URLS:
                m = pat.search(html_1)
                if m:
                    og_u = html.unescape(m.group(1)).strip()
                    if is_facebook_url(og_u) and "/share/" not in og_u.lower() and "/login" not in urlparse(og_u).path.lower():
                        resolved_target_url = og_u
                        break

        html_2, final_url_2, history_2 = await async_fb_fetch(resolved_target_url, HEADERS)
        candidate_urls_2 = [final_url_2] + history_2
        resolved_hint_2 = _pick_resolved_hint_url(resolved_target_url, html_2, candidate_urls_2)

        for cand_u in candidate_urls_2:
            redirect_uid = extract_uid_from_url_pattern(cand_u)
            if redirect_uid:
                extracted_name = parse_fb_name_from_html_and_url(
                    html_2, final_url_2, history_2, allow_username_fallback=False, target_uid=redirect_uid
                )
                return {
                    "url": url,
                    "uid": redirect_uid,
                    "fb_name": extracted_name if extracted_name else None,
                    "resolved_url": resolved_hint_2,
                    "success": True,
                    "source": "redirect_chrome",
                    "time": round(time.perf_counter() - started, 3),
                }

        uid_2 = parse_uid_from_html_fast(html_2, resolved_target_url, final_url_2)
        if uid_2:
            extracted_name = parse_fb_name_from_html_and_url(
                html_2, final_url_2, history_2, allow_username_fallback=False, target_uid=uid_2
            )
            return {
                "url": url,
                "uid": uid_2,
                "fb_name": extracted_name if extracted_name else None,
                "resolved_url": resolved_hint_2,
                "success": True,
                "source": "html_chrome",
                "time": round(time.perf_counter() - started, 3),
            }

        return {
            "url": url,
            "uid": None,
            "fb_name": None,
            "resolved_url": "",
            "success": False,
            "error": "Link đang DIE hoặc đã bị ẩn (Hãy gửi link có số ID hoặc gửi trực tiếp UID)",
            "time": round(time.perf_counter() - started, 3),
        }

# ============================================================
# CHECK LIVE / DIE ĐA LUỒNG HYBRID QUA GRAPH API
# ============================================================

_DIRECT_TIMEOUT = aiohttp.ClientTimeout(total=3.0, sock_connect=1.8, sock_read=2.2)
_PROXY_TIMEOUT = aiohttp.ClientTimeout(total=4.0, sock_connect=2.2, sock_read=2.8)

def _parse_graph_json(res_json: Any) -> str:
    if not isinstance(res_json, dict):
        return "ERROR"
    data = res_json.get("data") or res_json.get("dữ liệu")
    if not isinstance(data, dict):
        if "error" in res_json:
            return "DIE"
        return "ERROR"
    pic_url = str(data.get("url") or "")
    if not pic_url or "UlIqmHJn-SK.gif" in pic_url:
        return "DIE"
    if "height" not in data or "width" not in data:
        return "DIE"
    return "LIVE"

async def check_fb_uid(session: aiohttp.ClientSession, uid: str, retry_proxy: bool = False) -> str:
    url = f"https://graph.facebook.com/{uid}/picture?redirect=false"

    async with check_semaphore:
        has_proxy = bool(scan_config.get("use_proxy") and get_active_proxy_pool())
        now = time.time()
        try_direct = True
        is_probe = False

        if has_proxy and direct_ip_state["cooldown_until"] > 0.0:
            if now < direct_ip_state["cooldown_until"]:
                try_direct = False
            elif not direct_ip_state["probing"]:
                direct_ip_state["probing"] = True
                is_probe = True
            else:
                try_direct = False

        if try_direct:
            direct_ok = False
            try:
                async with session.get(url, timeout=_DIRECT_TIMEOUT) as resp:
                    if resp.status == 200:
                        data = await resp.json(content_type=None)
                        direct_ok = True
                        direct_ip_state["fail_count"] = 0
                        direct_ip_state["cooldown_until"] = 0.0
                        return _parse_graph_json(data)
                    if resp.status in (400, 404):
                        await resp.read()  # Đọc hết body nhỏ để giữ sống kết nối TLS Keep-Alive
                        direct_ok = True
                        direct_ip_state["fail_count"] = 0
                        direct_ip_state["cooldown_until"] = 0.0
                        return "DIE"
                    await resp.read()
            except Exception:
                pass
            finally:
                if is_probe:
                    direct_ip_state["probing"] = False

            if not direct_ok and has_proxy:
                direct_ip_state["fail_count"] += 1
                if is_probe or direct_ip_state["fail_count"] >= 8:
                    was_active = direct_ip_state["cooldown_until"] <= now
                    direct_ip_state["cooldown_until"] = time.time() + 120.0
                    if was_active:
                        print("[!] IP gốc Render bị giới hạn/timeout liên tiếp, tạm chuyển thẳng sang Proxy 120s...", flush=True)

        if has_proxy:
            attempts = 2 if retry_proxy else 1
            tried_px = None
            for _ in range(attempts):
                chosen_px = pick_next_proxy(exclude=tried_px)
                if not chosen_px:
                    break
                tried_px = chosen_px
                try:
                    async with session.get(
                        url,
                        proxy=chosen_px,
                        timeout=_PROXY_TIMEOUT,
                        ssl=False
                    ) as resp:
                        if resp.status == 200:
                            proxy_fail_counts[chosen_px] = 0
                            return _parse_graph_json(await resp.json(content_type=None))
                        if resp.status in (400, 404):
                            await resp.read()
                            proxy_fail_counts[chosen_px] = 0
                            return "DIE"
                        await resp.read()
                        if resp.status == 407:
                            evict_dead_proxy(chosen_px)
                        else:
                            mark_proxy_failure(chosen_px)
                except Exception:
                    mark_proxy_failure(chosen_px)
        return "ERROR"

async def check_uids_batch(
    session: aiohttp.ClientSession,
    uids: List[str],
    max_workers: Optional[int] = None,
    timeout: Optional[float] = None,
    retry_errors: bool = False,
    progress_cb=None
) -> dict[str, str]:
    if not uids:
        return {}
    total = len(uids)
    status_map: dict[str, str] = {}
    worker_count = max(1, min(max_workers or MAX_CONCURRENT_CHECK, total))
    cursor = 0
    done_cnt = 0

    async def _worker(do_retry_proxy: bool, target_list: List[str]):
        nonlocal cursor, done_cnt
        t_len = len(target_list)
        while True:
            if cursor >= t_len:
                return
            u = target_list[cursor]
            cursor += 1
            try:
                st = await check_fb_uid(session, u, retry_proxy=do_retry_proxy)
            except asyncio.CancelledError:
                raise
            except Exception:
                st = "ERROR"
            status_map[u] = st
            done_cnt += 1
            if done_cnt % 25 == 0:
                # Nhường CPU ngắn cho Telegram polling & Render ping khi quét 500-1000 UID
                await asyncio.sleep(0.01)
                if progress_cb:
                    try:
                        await progress_cb(done_cnt, total)
                    except Exception:
                        pass

    workers = [asyncio.create_task(_worker(False, uids)) for _ in range(worker_count)]
    try:
        if timeout:
            await asyncio.wait_for(asyncio.gather(*workers, return_exceptions=True), timeout=timeout)
        else:
            await asyncio.gather(*workers, return_exceptions=True)
    except asyncio.TimeoutError:
        for w in workers:
            if not w.done():
                w.cancel()
        await asyncio.gather(*workers, return_exceptions=True)
        print(f"[!] Cảnh báo: Vòng check {total} UID chạm timeout {timeout:.0f}s (đã giữ lại {len(status_map)}/{total} kết quả)", flush=True)

    if retry_errors:
        err_uids = [u for u in uids if status_map.get(u, "ERROR") == "ERROR"]
        if err_uids:
            cursor = 0
            retry_workers = [
                asyncio.create_task(_worker(True, err_uids))
                for _ in range(max(1, min(worker_count, len(err_uids))))
            ]
            try:
                retry_to = max(15.0, min(60.0, len(err_uids) * 0.4))
                await asyncio.wait_for(asyncio.gather(*retry_workers, return_exceptions=True), timeout=retry_to)
            except asyncio.TimeoutError:
                for w in retry_workers:
                    if not w.done():
                        w.cancel()
                await asyncio.gather(*retry_workers, return_exceptions=True)

    return status_map

def parse_targets_from_text(text: str, max_items: int = MAX_URLS) -> List[tuple[str, str, str]]:
    items: List[tuple[str, str, str]] = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = [p.strip() for p in line.split("|")]
        left = parts[0]
        note = parts[1] if len(parts) > 1 and parts[1] else "Không ghi chú"
        price = parts[2] if len(parts) > 2 and parts[2] else "0 đ"

        glued_urls = extract_urls(left)
        if len(glued_urls) > 1:
            for u in glued_urls:
                items.append((u, note, price))
        elif len(glued_urls) == 1:
            items.append((glued_urls[0], note, price))
        else:
            items.append((left, note, price))
        if len(items) >= max_items:
            break
    return items[:max_items]

# ============================================================
# GIAO DIỆN MENU & BÀN PHÍM TỐI ƯU GỌN GÀNG
# ============================================================

class Form(StatesGroup):
    waiting_for_add = State()
    waiting_for_dup_confirm = State()
    waiting_for_step_note = State()
    waiting_for_step_price = State()
    waiting_for_quick_check = State()
    waiting_for_extract = State()
    waiting_for_add_user = State()
    waiting_for_add_proxy = State()
    waiting_for_broadcast = State()

def main_menu_kb(user_id: int):
    rows = db_get_user_uids(user_id)
    kb = InlineKeyboardBuilder()
    kb.button(text="➕ Thêm UID / Link FB", callback_data="menu_add")
    kb.button(text=f"📋 Danh sách ({len(rows)})", callback_data="menu_list")
    kb.button(text="⚡ Check LIVE/DIE", callback_data="menu_quick")
    kb.button(text="🔗 Tách Link FB", callback_data="menu_extract")
    kb.button(text=f"⚙️ Tốc độ ({scan_config['interval']}s)", callback_data="menu_speed")
    kb.button(text="📖 Hướng dẫn", callback_data="menu_help")
    if is_admin(user_id):
        kb.button(text="🌐 Proxy", callback_data="admin_proxy")
        kb.button(text="👑 Quản lý User", callback_data="admin_users")
        kb.button(text="📢 Thông báo All", callback_data="admin_broadcast")
    kb.button(text="🔄 Làm mới Dashboard", callback_data="menu_home")
    if is_admin(user_id):
        kb.adjust(2, 2, 2, 3, 1)
    else:
        kb.adjust(2, 2, 2, 1)
    return kb.as_markup()

def back_home_kb():
    kb = InlineKeyboardBuilder()
    kb.button(text="🏠 Về trang chủ", callback_data="menu_home")
    return kb.as_markup()

def duplicate_confirm_kb():
    kb = InlineKeyboardBuilder()
    kb.button(text="✏️ Sửa lại Ghi chú / Giá", callback_data="dup_overwrite")
    kb.button(text="❌ Hủy (Giữ nguyên)", callback_data="menu_home")
    kb.adjust(1, 1)
    return kb.as_markup()

def step_note_kb():
    kb = InlineKeyboardBuilder()
    kb.button(text="⏭ Bỏ qua ghi chú", callback_data="skip_step_note")
    kb.button(text="❌ Hủy", callback_data="menu_home")
    kb.adjust(2)
    return kb.as_markup()

def step_price_kb():
    kb = InlineKeyboardBuilder()
    kb.button(text="⏭ Bỏ qua (0 đ)", callback_data="skip_step_price")
    kb.button(text="❌ Hủy", callback_data="menu_home")
    kb.adjust(2)
    return kb.as_markup()

def unauthorized_kb(user_id: int):
    kb = InlineKeyboardBuilder()
    kb.button(text="📨 Xin cấp quyền sử dụng Bot", callback_data=f"req_access_{user_id}")
    return kb.as_markup()

def alert_action_kb(uid: str, is_watching: bool = True):
    kb = InlineKeyboardBuilder()
    if is_watching:
        kb.button(text="🔕 Bỏ theo dõi", callback_data=f"unwatch_{uid}")
    else:
        kb.button(text="🔄 Theo dõi lại", callback_data=f"rewatch_{uid}")
    kb.button(text="🌐 Mở FB", url=f"https://facebook.com/{uid}")
    kb.adjust(2)
    return kb.as_markup()

def format_dashboard(user_id: int) -> str:
    rows = db_get_user_uids(user_id)
    total = len(rows)
    live_cnt = sum(1 for r in rows if r[4] == "LIVE")
    die_cnt = sum(1 for r in rows if r[4] == "DIE")
    uptime_str = format_duration(int(time.time() - scan_config["start_time"]))

    proxy_str = (
        f"Bật ({len(webshare_proxies) + len(live_proxies)} LIVE / {len(proxy_sources['api_urls'])} API)"
        if scan_config["use_proxy"] else "Tắt (IP gốc)"
    )
    role_str = "👑 ADMIN" if is_admin(user_id) else "👤 Thành viên"

    return (
        "⚡ <b>FB UID MONITOR PRO 24/7</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"👤 <b>Tài khoản:</b> <code>{role_str}</code> | 🛡 <b>Uptime:</b> <code>{uptime_str}</code>\n"
        f"📊 <b>Đang canh:</b> <b>{total} UID</b>  (🟢 LIVE: <b>{live_cnt}</b> | 🔴 DIE: <b>{die_cnt}</b>)\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"⏱ <b>Tốc độ quét:</b> <code>{scan_config['interval']}s/vòng</code> ({scan_config['last_latency_ms']}ms)\n"
        f"🌐 <b>Proxy xoay:</b> <code>{proxy_str}</code>\n"
        f"💾 <b>Dữ liệu:</b> <code>{'Cloud PostgreSQL + RAM' if USE_POSTGRES else 'SQLite + RAM'}</code>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "💡 <i>Dán thẳng <b>Link FB</b> (kể cả link <code>/share/</code>, link username) hoặc <b>UID</b> vào chat để thêm nhanh!</i>"
    )

def deny_text(user_id: int) -> str:
    return (
        "⛔ <b>BẠN CHƯA ĐƯỢC CẤP QUYỀN!</b>\n"
        f"🆔 <b>Telegram ID:</b> <code>{user_id}</code>\n"
        "Bấm nút bên dưới để gửi yêu cầu duyệt tới Admin:"
    )

# ============================================================
# LỆNH HỆ THỐNG (/start, /help, /thongbao)
# ============================================================

@dp.message(Command("start", "help"))
async def cmd_start(message: types.Message, state: FSMContext):
    await register_bot_user_fast(message.from_user)
    await state.clear()
    uid = message.from_user.id
    if not is_authorized(uid):
        return await message.answer(deny_text(uid), parse_mode="HTML", reply_markup=unauthorized_kb(uid))
    await message.answer(
        format_dashboard(uid),
        parse_mode="HTML",
        disable_web_page_preview=True,
        reply_markup=main_menu_kb(uid)
    )

async def execute_broadcast(sender_msg: types.Message, content_text: str):
    all_uids = get_all_broadcast_user_ids()
    wait_msg = await sender_msg.answer(f"📢 <i>Đang gửi tới {len(all_uids)} user...</i>", parse_mode="HTML")
    broadcast_html = (
        "📢 <b>THÔNG BÁO TỪ ADMIN</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"{html_escape(content_text)}\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"⏰ <i>{get_now_full_str()}</i>"
    )
    ok, fail = 0, 0
    for target_id in all_uids:
        try:
            await bot.send_message(target_id, broadcast_html, parse_mode="HTML")
            ok += 1
            await asyncio.sleep(0.05)
        except Exception:
            fail += 1

    await safe_edit_text(
        wait_msg,
        f"✅ <b>ĐÃ GỬI THÔNG BÁO!</b>\n🟢 Thành công: <code>{ok}</code> | 🔴 Lỗi: <code>{fail}</code>",
        reply_markup=main_menu_kb(sender_msg.from_user.id)
    )

@dp.message(Command("thongbao", "broadcast"))
async def cmd_broadcast(message: types.Message, state: FSMContext):
    if not is_admin(message.from_user.id):
        return
    parts = (message.text or "").split(maxsplit=1)
    if len(parts) < 2 or not parts[1].strip():
        await state.set_state(Form.waiting_for_broadcast)
        return await message.answer("📢 Nhập nội dung thông báo muốn gửi toàn hệ thống:", reply_markup=back_home_kb())
    await state.clear()
    await execute_broadcast(message, parts[1].strip())

# ============================================================
# NÚT BỎ THEO DÕI / THEO DÕI LẠI NGAY DƯỚI THÔNG BÁO BIẾN ĐỘNG
# ============================================================

@dp.callback_query(F.data.startswith("unwatch_"))
async def cb_unwatch_from_alert(call: types.CallbackQuery):
    uid = call.data.replace("unwatch_", "").strip()
    user_id = call.from_user.id
    removed = await asyncio.to_thread(db_remove_uid, user_id, uid)
    if removed:
        if len(unwatched_backup) > 200:
            unwatched_backup.clear()
        unwatched_backup[(user_id, uid)] = removed
    try:
        await call.message.edit_reply_markup(reply_markup=alert_action_kb(uid, is_watching=False))
    except Exception:
        pass
    await call.answer(f"🔕 Đã ngừng theo dõi UID {uid}!", show_alert=False)

@dp.callback_query(F.data.startswith("rewatch_"))
async def cb_rewatch_from_alert(call: types.CallbackQuery):
    uid = call.data.replace("rewatch_", "").strip()
    user_id = call.from_user.id
    saved = unwatched_backup.get((user_id, uid))
    if saved:
        _, _, fb_name, note, price, status, _, _, _ = saved
    else:
        session = await get_http_session()
        st, fetched_name = await asyncio.gather(
            check_fb_uid(session, uid),
            fetch_fb_name_async(session, uid)
        )
        status = st if st in ("LIVE", "DIE") else "DIE"
        fb_name = fetched_name if (fetched_name and fetched_name != "None") else "None"
        note, price = "Khôi phục canh", "0 đ"

    await asyncio.to_thread(db_add_uid, user_id, uid, note, price, status, fb_name)
    try:
        await call.message.edit_reply_markup(reply_markup=alert_action_kb(uid, is_watching=True))
    except Exception:
        pass
    await call.answer(f"🔄 Đã bật theo dõi lại UID {uid}!", show_alert=False)

# ============================================================
# LUỒNG HỎI TỪNG BƯỚC SIÊU TỐC + KIỂM TRA CHỐNG TRÙNG UID
# ============================================================

async def start_interactive_uid_wizard(message: types.Message, state: FSMContext, raw_target: str, user_id: Optional[int] = None):
    u_id = user_id or message.from_user.id
    wait_msg = await message.answer("⚡ <i>Đang nhận diện UID & Tên FB...</i>", parse_mode="HTML")
    t_start = time.perf_counter()
    ext = await get_uid_async(raw_target)
    uid = str(ext.get("uid") or "")

    if not ext.get("success") or not uid.isdigit():
        await safe_edit_text(
            wait_msg,
            f"❌ <b>Không lấy được UID từ dữ liệu:</b>\n<code>{html_escape(raw_target[:60])}</code>\n"
            f"<i>{html_escape(str(ext.get('error', 'Không hợp lệ')))}</i>",
            reply_markup=back_home_kb()
        )
        return

    session = await get_http_session()
    existing_record = db_get_single_uid(u_id, uid)
    old_fb_name = existing_record[2] if existing_record else "None"
    pre_extracted_name = ext.get("fb_name")
    hint_url = ext.get("resolved_url", "")
    has_real_pre_name = bool(pre_extracted_name and pre_extracted_name != "None" and not str(pre_extracted_name).startswith("@"))
    has_real_old_name = bool(old_fb_name and old_fb_name != "None" and not str(old_fb_name).startswith("@"))

    if has_real_pre_name or has_real_old_name:
        st = await check_fb_uid(session, uid)
        candidate_name = pre_extracted_name if has_real_pre_name else old_fb_name
    else:
        st, candidate_name = await asyncio.gather(
            check_fb_uid(session, uid),
            fetch_fb_name_async(session, uid, hint_url=hint_url)
        )
        if (not candidate_name or candidate_name == "None") and pre_extracted_name and pre_extracted_name != "None":
            candidate_name = pre_extracted_name

    final_st = st if st in ("LIVE", "DIE") else "DIE"
    icon = "🟢 LIVE" if final_st == "LIVE" else "🔴 DIE"

    fb_name = (
        candidate_name if (candidate_name and candidate_name != "None")
        else (old_fb_name if (old_fb_name and old_fb_name != "None") else "None")
    )

    if existing_record and fb_name != "None" and (not old_fb_name or old_fb_name == "None" or str(old_fb_name).startswith("@")):
        await asyncio.to_thread(db_bulk_update_fb_names, {uid: fb_name})

    await state.update_data(wizard_uid=uid, wizard_status=final_st, wizard_fb_name=fb_name)
    elapsed_s = round(time.perf_counter() - t_start, 2)

    if existing_record:
        _, _, ex_fb_name, ex_note, ex_price, ex_status, ex_added_at, _, ex_created_ts = existing_record
        display_name = fb_name if fb_name != "None" else ex_fb_name
        tracked_str = format_duration(int(time.time()) - int(ex_created_ts or time.time()))
        await state.set_state(Form.waiting_for_dup_confirm)
        await safe_edit_text(
            wait_msg,
            "⚠️ <b>CẢNH BÁO: UID ĐÃ CÓ TRONG DANH SÁCH!</b>\n"
            "━━━━━━━━━━━━━━━━━━\n"
            f"🆔 <b>UID:</b> <a href='https://facebook.com/{uid}'>{uid}</a> ({icon})\n"
            f"👤 <b>Tên FB:</b> <code>{html_escape(str(display_name))}</code>\n"
            f"📝 <b>Ghi chú hiện tại:</b> {html_escape(str(ex_note))}\n"
            f"💰 <b>Giá hiện tại:</b> <code>{html_escape(str(ex_price))}</code>\n"
            f"📅 <b>Đã thêm lúc:</b> <code>{ex_added_at}</code> (Canh được <code>{tracked_str}</code>)\n"
            "━━━━━━━━━━━━━━━━━━\n"
            "💡 <i>UID này đang được theo dõi sẵn rồi. Bạn muốn sửa lại Ghi chú/Giá hay giữ nguyên?</i>",
            reply_markup=duplicate_confirm_kb()
        )
        return

    await state.set_state(Form.waiting_for_step_note)
    await safe_edit_text(
        wait_msg,
        f"✅ <b>ĐÃ NHẬN DIỆN ({elapsed_s}s)</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"🆔 <b>UID:</b> <code>{uid}</code> ({icon})\n"
        f"👤 <b>Tên FB:</b> <code>{html_escape(fb_name)}</code>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "📝 <b>Bước 1/2:</b> Nhập <b>Ghi chú</b> cho UID này (hoặc bấm Bỏ qua):",
        reply_markup=step_note_kb()
    )

@dp.callback_query(F.data == "dup_overwrite")
async def cb_dup_overwrite(call: types.CallbackQuery, state: FSMContext):
    data = await state.get_data()
    uid = data.get("wizard_uid", "")
    fb_name = data.get("wizard_fb_name", "None")
    icon = "🟢 LIVE" if data.get("wizard_status") == "LIVE" else "🔴 DIE"

    await state.set_state(Form.waiting_for_step_note)
    await safe_edit_text(
        call.message,
        f"✏️ <b>CẬP NHẬT LẠI THÔNG TIN UID</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"🆔 <b>UID:</b> <code>{uid}</code> ({icon})\n"
        f"👤 <b>Tên FB:</b> <code>{html_escape(fb_name)}</code>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "📝 <b>Bước 1/2:</b> Nhập <b>Ghi chú mới</b> cho UID này (hoặc bấm Bỏ qua):",
        reply_markup=step_note_kb()
    )
    await call.answer()

@dp.message(Form.waiting_for_step_note)
async def process_step_note(message: types.Message, state: FSMContext):
    note = (message.text or "").strip() or "Không ghi chú"
    await state.update_data(wizard_note=note)
    await state.set_state(Form.waiting_for_step_price)

    data = await state.get_data()
    uid = data.get("wizard_uid", "")
    fb_name = data.get("wizard_fb_name", "None")
    icon = "🟢 LIVE" if data.get("wizard_status") == "LIVE" else "🔴 DIE"

    await message.answer(
        f"🆔 <b>UID:</b> <code>{uid}</code> ({icon})\n"
        f"👤 <b>Tên FB:</b> <code>{html_escape(fb_name)}</code>\n"
        f"📝 <b>Ghi chú:</b> {html_escape(note)}\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "💰 <b>Bước 2/2:</b> Nhập <b>Giá tiền</b> (VD: <i>500k</i>, <i>1tr5</i>):",
        parse_mode="HTML",
        reply_markup=step_price_kb()
    )

@dp.callback_query(F.data == "skip_step_note")
async def cb_skip_step_note(call: types.CallbackQuery, state: FSMContext):
    await state.update_data(wizard_note="Không ghi chú")
    await state.set_state(Form.waiting_for_step_price)

    data = await state.get_data()
    uid = data.get("wizard_uid", "")
    fb_name = data.get("wizard_fb_name", "None")
    icon = "🟢 LIVE" if data.get("wizard_status") == "LIVE" else "🔴 DIE"

    await safe_edit_text(
        call.message,
        f"🆔 <b>UID:</b> <code>{uid}</code> ({icon})\n"
        f"👤 <b>Tên FB:</b> <code>{html_escape(fb_name)}</code>\n"
        "📝 <b>Ghi chú:</b> <i>Không ghi chú</i>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "💰 <b>Bước 2/2:</b> Nhập <b>Giá tiền</b> (VD: <i>500k</i>, <i>1tr5</i>):",
        reply_markup=step_price_kb()
    )
    await call.answer()

async def finalize_wizard_save(user_id: int, state: FSMContext, price_str: str) -> str:
    data = await state.get_data()
    uid = data.get("wizard_uid", "")
    status = data.get("wizard_status", "DIE")
    fb_name = data.get("wizard_fb_name", "None")
    note = data.get("wizard_note", "Không ghi chú")

    added_time_str = await asyncio.to_thread(db_add_uid, user_id, uid, note, price_str, status, fb_name)
    await state.clear()

    icon = "🟢 LIVE" if status == "LIVE" else "🔴 DIE"
    return (
        "🎉 <b>ĐÃ LƯU VÀO HỆ THỐNG CANH 24/7</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"🆔 <b>UID:</b> <a href='https://facebook.com/{uid}'>{uid}</a> ({icon})\n"
        f"👤 <b>Tên FB:</b> <code>{html_escape(fb_name)}</code>\n"
        f"📝 <b>Ghi chú:</b> {html_escape(note)} | 💰 <b>Giá:</b> <code>{html_escape(price_str)}</code>\n"
        f"📅 <b>Bắt đầu canh:</b> <code>{added_time_str}</code>"
    )

@dp.message(Form.waiting_for_step_price)
async def process_step_price(message: types.Message, state: FSMContext):
    price = (message.text or "").strip() or "0 đ"
    summary_html = await finalize_wizard_save(message.from_user.id, state, price)
    await message.answer(
        summary_html,
        parse_mode="HTML",
        disable_web_page_preview=True,
        reply_markup=main_menu_kb(message.from_user.id)
    )

@dp.callback_query(F.data == "skip_step_price")
async def cb_skip_step_price(call: types.CallbackQuery, state: FSMContext):
    summary_html = await finalize_wizard_save(call.from_user.id, state, "0 đ")
    await safe_edit_text(call.message, summary_html, reply_markup=main_menu_kb(call.from_user.id))
    await call.answer("Đã lưu thành công!")

@dp.callback_query(F.data == "admin_broadcast")
async def cb_admin_broadcast(call: types.CallbackQuery, state: FSMContext):
    if not is_admin(call.from_user.id):
        return await call.answer("⛔ Chỉ dành cho Admin!", show_alert=True)
    await state.set_state(Form.waiting_for_broadcast)
    total_users = len(get_all_broadcast_user_ids())
    await safe_edit_text(
        call.message,
        f"📢 <b>GỬI THÔNG BÁO ({total_users} User)</b>\nNhập nội dung thông báo vào khung chat:",
        reply_markup=back_home_kb()
    )
    await call.answer()

@dp.message(Form.waiting_for_broadcast)
async def process_broadcast_message(message: types.Message, state: FSMContext):
    if not is_admin(message.from_user.id):
        return
    content = (message.text or "").strip()
    if not content:
        return await message.answer("⚠️ Nội dung trống!", reply_markup=back_home_kb())
    await state.clear()
    await execute_broadcast(message, content)

# ============================================================
# QUẢN TRỊ USER & PHÂN QUYỀN (ADMIN PANEL)
# ============================================================

@dp.callback_query(F.data.startswith("req_access_"))
async def cb_request_access(call: types.CallbackQuery):
    await register_bot_user_fast(call.from_user)
    uid = call.from_user.id
    full_name = html_escape(call.from_user.full_name or "Không tên")
    username = f"@{html_escape(call.from_user.username)}" if call.from_user.username else "Không có"

    kb = InlineKeyboardBuilder()
    kb.button(text="✅ Duyệt User", callback_data=f"approve_{uid}")
    kb.button(text="👑 Cấp Phó Admin", callback_data=f"makeadmin_{uid}")
    kb.adjust(2)

    try:
        await bot.send_message(
            ADMIN_ID,
            f"🔔 <b>YÊU CẦU CẤP QUYỀN</b>\n👤 {full_name} ({username})\n🆔 <code>{uid}</code>",
            parse_mode="HTML",
            reply_markup=kb.as_markup()
        )
        await call.answer("✅ Đã gửi yêu cầu tới Admin!", show_alert=True)
    except Exception:
        await call.answer("⚠️ Không thể gửi tới Admin!", show_alert=True)

@dp.callback_query(F.data.startswith("approve_"))
async def cb_approve_user(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return
    target_id = int(call.data.replace("approve_", ""))
    await asyncio.to_thread(db_add_user, target_id, f"User_{target_id}", "user")
    await safe_edit_text(call.message, f"✅ Đã duyệt User <code>{target_id}</code>!")
    try:
        await bot.send_message(target_id, "🎉 <b>Bạn đã được cấp quyền!</b> Gõ /start để dùng Bot.", parse_mode="HTML")
    except Exception:
        pass

@dp.callback_query(F.data.startswith("makeadmin_"))
async def cb_make_admin(call: types.CallbackQuery):
    if call.from_user.id != ADMIN_ID:
        return
    target_id = int(call.data.replace("makeadmin_", ""))
    await asyncio.to_thread(db_add_user, target_id, f"Admin_{target_id}", "admin")
    await safe_edit_text(call.message, f"👑 Đã cấp quyền Admin cho <code>{target_id}</code>!")

@dp.callback_query(F.data == "admin_users")
async def cb_admin_users(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return await call.answer("⛔ Chỉ dành cho Admin!", show_alert=True)

    users = db_get_users()
    mode_btn = "🔓 Chế độ: Công khai" if scan_config["public_mode"] else "🔒 Chế độ: Riêng tư"

    kb = InlineKeyboardBuilder()
    kb.button(text="➕ Thêm User", callback_data="adm_add_user")
    kb.button(text=mode_btn, callback_data="adm_toggle_public")

    lines = [
        "👑 <b>QUẢN LÝ USER</b>\n"
        "━━━━━━━━━━━━━━━━━━"
    ]
    del_cnt = 0
    for u_id, name, role, added_at in users:
        badge = "👑" if role == "admin" else "👤"
        lines.append(f"{badge} <code>{u_id}</code> ({html_escape(str(name))})")
        if int(u_id) != ADMIN_ID:
            kb.button(text=f"❌ Xóa {u_id}", callback_data=f"adm_del_user_{u_id}")
            del_cnt += 1

    kb.button(text="🏠 Về trang chủ", callback_data="menu_home")
    layout = [2] + [2] * (del_cnt // 2) + ([1] if del_cnt % 2 else []) + [1]
    kb.adjust(*layout)

    await safe_edit_text(call.message, "\n".join(lines), reply_markup=kb.as_markup())
    await call.answer()

@dp.callback_query(F.data == "adm_toggle_public")
async def cb_toggle_public(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return
    scan_config["public_mode"] = not scan_config["public_mode"]
    await cb_admin_users(call)

@dp.callback_query(F.data.startswith("adm_del_user_"))
async def cb_del_user(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return
    u_id = int(call.data.replace("adm_del_user_", ""))
    await asyncio.to_thread(db_remove_user, u_id)
    await cb_admin_users(call)

@dp.callback_query(F.data == "adm_add_user")
async def cb_adm_add_user(call: types.CallbackQuery, state: FSMContext):
    if not is_admin(call.from_user.id):
        return
    await state.set_state(Form.waiting_for_add_user)
    await safe_edit_text(call.message, "➕ Nhập <code>User_ID | Tên</code>:", reply_markup=back_home_kb())
    await call.answer()

@dp.message(Form.waiting_for_add_user)
async def process_adm_add_user(message: types.Message, state: FSMContext):
    if not is_admin(message.from_user.id):
        return
    parts = (message.text or "").split("|", 1)
    uid_str = parts[0].strip()
    name = parts[1].strip() if len(parts) > 1 else "Thành viên"
    if not uid_str.isdigit():
        return await message.answer("⚠️ ID phải là số!", reply_markup=back_home_kb())
    await asyncio.to_thread(db_add_user, int(uid_str), name, "user")
    await state.clear()
    await message.answer(f"✅ Đã thêm <code>{uid_str}</code>!", parse_mode="HTML", reply_markup=main_menu_kb(message.from_user.id))

# ============================================================
# QUẢN LÝ PROXY (ADMIN)
# ============================================================

@dp.callback_query(F.data == "admin_proxy")
async def cb_admin_proxy(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return await call.answer("⛔ Chỉ dành cho Admin!", show_alert=True)

    toggle_text = "🟢 Proxy: Đang BẬT" if scan_config["use_proxy"] else "🔴 Proxy: Đang TẮT"
    ws_preview = "\n".join(f"• <code>{html_escape(mask_proxy_display(p))}</code>" for p in webshare_proxies[:8]) or "<i>Trống</i>"

    text = (
        "🌐 <b>QUẢN LÝ HỆ THỐNG PROXY</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"🔗 <b>Link API gộp:</b> <code>{len(proxy_sources['api_urls'])} link</code>\n"
        f"⚡ <b>Proxy Chính LIVE:</b> <code>{len(webshare_proxies)} proxy</code>\n"
        f"🌍 <b>Proxy Free LIVE:</b> <code>{len(live_proxies)} proxy</code>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"{ws_preview}"
    )

    kb = InlineKeyboardBuilder()
    kb.button(text="🩺 Kiểm tra & Đồng bộ", callback_data="px_reload_ws")
    kb.button(text="➕ Nạp API / Proxy", callback_data="px_add_manual")
    kb.button(text="🔄 Săn Proxy Free", callback_data="px_fetch_free")
    kb.button(text=toggle_text, callback_data="px_toggle")
    kb.button(text="🗑 Xóa Proxy lẻ", callback_data="px_clear")
    kb.button(text="🔄 Reset API gốc", callback_data="px_reset_apis")
    kb.button(text="🏠 Về trang chủ", callback_data="menu_home")
    kb.adjust(2, 2, 2, 1)

    await safe_edit_text(call.message, text, reply_markup=kb.as_markup())
    await call.answer()

@dp.callback_query(F.data == "px_reload_ws")
async def cb_px_reload_ws(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return
    await call.answer("🩺 Đang kiểm tra Proxy...", show_alert=False)
    stats = await fetch_webshare_proxies(verify_live=True)
    await call.message.answer(
        f"🩺 <b>ĐỒNG BỘ PROXY:</b> 🔗 <code>{len(proxy_sources['api_urls'])} API</code> | "
        f"🟢 Sống: <code>{stats['alive']}</code> | 🔴 Đã lọc DIE: <code>{stats['dead_removed']}</code>",
        parse_mode="HTML"
    )
    await cb_admin_proxy(call)

@dp.callback_query(F.data == "px_toggle")
async def cb_px_toggle(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return
    scan_config["use_proxy"] = not scan_config["use_proxy"]
    await cb_admin_proxy(call)

@dp.callback_query(F.data == "px_fetch_free")
async def cb_px_fetch_free(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return
    await call.answer("⏳ Đang săn Proxy Free...", show_alert=False)
    await fetch_and_filter_free_proxies(max_test=200)
    await cb_admin_proxy(call)

@dp.callback_query(F.data == "px_clear")
async def cb_px_clear(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return
    live_proxies.clear()
    proxy_sources["manual_list"].clear()
    proxy_sources["dirty"] = True
    await asyncio.to_thread(save_proxy_sources_to_db)
    await fetch_webshare_proxies(verify_live=True)
    await cb_admin_proxy(call)

@dp.callback_query(F.data == "px_reset_apis")
async def cb_px_reset_apis(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return
    proxy_sources["api_urls"] = [WEBSHARE_DOWNLOAD_URL] if WEBSHARE_DOWNLOAD_URL else []
    proxy_sources["dirty"] = True
    await asyncio.to_thread(save_proxy_sources_to_db)
    await fetch_webshare_proxies(verify_live=True)
    await cb_admin_proxy(call)

@dp.callback_query(F.data == "px_add_manual")
async def cb_px_add_manual(call: types.CallbackQuery, state: FSMContext):
    if not is_admin(call.from_user.id):
        return
    await state.set_state(Form.waiting_for_add_proxy)
    await safe_edit_text(
        call.message,
        "➕ <b>NẠP THÊM LINK API HOẶC PROXY LẺ</b>\nGửi Link API <code>https://...</code> hoặc <code>ip:port:user:pass</code>:",
        reply_markup=back_home_kb()
    )
    await call.answer()

@dp.message(Form.waiting_for_add_proxy)
async def process_add_manual_proxy(message: types.Message, state: FSMContext):
    if not is_admin(message.from_user.id):
        return
    raw_text = (message.text or "").strip()
    wait_msg = await message.answer("🩺 <i>Đang nạp và lọc Proxy...</i>", parse_mode="HTML")

    api_links = re.findall(r"https?://[^\s\"'<>]+", raw_text)
    if api_links:
        for u in api_links:
            if u.strip() not in proxy_sources["api_urls"]:
                proxy_sources["api_urls"].append(u.strip())
    else:
        for line in raw_text.splitlines():
            p = normalize_proxy_format(line)
            if p and p not in proxy_sources["manual_list"]:
                proxy_sources["manual_list"].append(p)

    proxy_sources["dirty"] = True
    await asyncio.to_thread(save_proxy_sources_to_db)
    stats = await fetch_webshare_proxies(verify_live=True)
    await state.clear()
    await safe_edit_text(
        wait_msg,
        f"✅ <b>ĐỒNG BỘ XONG!</b>\n🔗 Tổng API: <code>{len(proxy_sources['api_urls'])}</code> | 🟢 LIVE: <code>{stats['alive']}</code> | 🔴 Loại: <code>{stats['dead_removed']}</code>",
        reply_markup=main_menu_kb(message.from_user.id)
    )

# ============================================================
# DANH SÁCH ĐANG CANH & THÊM HÀNG LOẠT SIÊU TỐC (CHỐNG TRÙNG UID)
# ============================================================

@dp.callback_query(F.data == "menu_home")
async def cb_home(call: types.CallbackQuery, state: FSMContext):
    await register_bot_user_fast(call.from_user)
    uid = call.from_user.id
    if not is_authorized(uid):
        return await call.answer("⛔ Bạn chưa được cấp quyền!", show_alert=True)
    if state:
        await state.clear()
    await safe_edit_text(call.message, format_dashboard(uid), reply_markup=main_menu_kb(uid))
    await call.answer()

@dp.callback_query(F.data == "menu_help")
async def cb_help(call: types.CallbackQuery):
    help_text = (
        "📖 <b>HƯỚNG DẪN NHANH</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "• <b>Thêm nhanh:</b> Dán thẳng Link FB (hỗ trợ cả link <code>/share/</code>, link username) hoặc UID vào chat.\n"
        "• <b>Tự động lấy Tên FB:</b> Tự động bóc tách Tên FB và cập nhật ngay khi tài khoản LIVE.\n"
        "• <b>Thêm nhiều:</b> <code>UID hoặc Link | Ghi chú | Giá tiền</code>"
    )
    await safe_edit_text(call.message, help_text, reply_markup=back_home_kb())
    await call.answer()

@dp.callback_query(F.data == "menu_add")
async def cb_add(call: types.CallbackQuery, state: FSMContext):
    if not is_authorized(call.from_user.id):
        return
    await state.set_state(Form.waiting_for_add)
    await safe_edit_text(
        call.message,
        "➕ <b>THÊM UID / LINK FB</b>\nGửi 1 Link/UID (tự hỏi từng bước) hoặc nhiều dòng:\n<code>UID/Link | Ghi chú | Giá</code>",
        reply_markup=back_home_kb()
    )
    await call.answer()

async def process_batch_add_items(message: types.Message, state: FSMContext, items: List[tuple[str, str, str]]):
    user_id = message.from_user.id
    wait_msg = await message.answer(f"⚡ <i>Đang xử lý đồng thời {len(items)} mục...</i>", parse_mode="HTML")
    raw_ext = await asyncio.gather(*(get_uid_async(raw) for raw, _, _ in items), return_exceptions=True)
    extracted_list = [r if isinstance(r, dict) else {"success": False, "uid": None} for r in raw_ext]

    valid_entries = []
    duplicate_entries = []
    failed_entries = []
    seen_in_batch = set()

    for (raw, note, price), ext in zip(items, extracted_list):
        uid = str(ext.get("uid") or "")
        if ext.get("success") and uid.isdigit():
            if uid in seen_in_batch:
                duplicate_entries.append(f"• <code>{uid}</code> <i>(Trùng lặp 2 lần trong tin nhắn)</i>")
                continue
            seen_in_batch.add(uid)

            existing = db_get_single_uid(user_id, uid)
            if existing:
                ex_name, ex_note = existing[2], existing[3]
                duplicate_entries.append(
                    f"• <code>{uid}</code> — Đã có sẵn (👤 <code>{html_escape(str(ex_name))}</code> | 📝 {html_escape(str(ex_note))})"
                )
                continue

            valid_entries.append((uid, note, price, ext.get("fb_name"), ext.get("resolved_url", "")))
        else:
            failed_entries.append(f"• <code>{html_escape(raw[:35])}</code>")

    added_lines = []
    if valid_entries:
        session = await get_http_session()
        valid_uids = [u for u, _, _, _, _ in valid_entries]
        status_map = await check_uids_batch(session, valid_uids, retry_errors=True)
        statuses = [status_map.get(u, "ERROR") for u in valid_uids]

        # Nếu thêm số lượng lớn (>20 UID), lưu ngay để không treo lâu; tên FB sẽ được luồng nền bổ sung dần
        if len(valid_entries) <= 20:
            name_tasks = [
                asyncio.sleep(0, result=pre_name)
                if (pre_name and pre_name != "None" and not str(pre_name).startswith("@"))
                else fetch_fb_name_async(session, u, hint_url=h_url)
                for u, _, _, pre_name, h_url in valid_entries
            ]
            raw_names = await asyncio.gather(*name_tasks, return_exceptions=True)
            fetched_names = [n if isinstance(n, str) else "None" for n in raw_names]
        else:
            fetched_names = [
                pre_name if (pre_name and pre_name != "None") else "None"
                for _, _, _, pre_name, _ in valid_entries
            ]

        batch_to_save = []
        for (uid, note, price, pre_name, _), st, cand_name in zip(valid_entries, statuses, fetched_names):
            final_st = st if st in ("LIVE", "DIE") else "DIE"
            final_name = (
                cand_name if (cand_name and cand_name != "None")
                else (pre_name if (pre_name and pre_name != "None") else "None")
            )
            batch_to_save.append((uid, final_name, note, price, final_st))

        saved_records = await asyncio.to_thread(db_add_uids_batch, user_id, batch_to_save)
        for uid_str, clean_fb_name, clean_note, clean_price, final_st, _ in saved_records:
            icon = "🟢" if final_st == "LIVE" else "🔴"
            added_lines.append(
                f"{icon} <code>{uid_str}</code> • 💰 <code>{html_escape(clean_price)}</code>\n"
                f"├ 👤 Tên FB: <code>{html_escape(clean_fb_name)}</code>\n"
                f"└ 📝 {html_escape(clean_note)}"
            )

    await state.clear()
    msg_out = f"✅ <b>ĐÃ THÊM MỚI {len(added_lines)} UID:</b>\n━━━━━━━━━━━━━━━━━━\n"
    msg_out += ("\n".join(added_lines) if added_lines else "<i>Không có UID mới nào được thêm.</i>")

    if duplicate_entries:
        msg_out += f"\n\n⚠️ <b>BỎ QUA {len(duplicate_entries)} UID BỊ TRÙNG:</b>\n" + "\n".join(duplicate_entries)
    if failed_entries:
        msg_out += "\n\n❌ <b>Không lấy được UID:</b>\n" + "\n".join(failed_entries)

    await safe_edit_text(wait_msg, msg_out, reply_markup=main_menu_kb(user_id))

@dp.message(Form.waiting_for_add)
async def process_add_uids(message: types.Message, state: FSMContext):
    if not is_authorized(message.from_user.id):
        return
    raw_text = (message.text or "").strip()
    if not raw_text:
        return
    lines = [l.strip() for l in raw_text.splitlines() if l.strip()]
    if len(lines) == 1 and "|" not in lines[0] and len(extract_urls(lines[0])) <= 1:
        return await start_interactive_uid_wizard(message, state, lines[0], user_id=message.from_user.id)
    await process_batch_add_items(message, state, parse_targets_from_text(raw_text, max_items=MAX_BATCH_ADD))

async def render_uid_list_page(call: types.CallbackQuery, page: int = 0, filter_mode: str = "all"):
    if not is_authorized(call.from_user.id):
        return await call.answer("⛔ Bạn chưa được cấp quyền!", show_alert=True)

    all_rows = db_get_user_uids(call.from_user.id)
    if not all_rows:
        await safe_edit_text(call.message, "📭 <b>Danh sách đang trống!</b>", reply_markup=back_home_kb())
        return await call.answer()

    live_total = sum(1 for r in all_rows if r[4] == "LIVE")
    die_total = len(all_rows) - live_total

    if filter_mode == "LIVE":
        rows = [r for r in all_rows if r[4] == "LIVE"]
    elif filter_mode == "DIE":
        rows = [r for r in all_rows if r[4] != "LIVE"]
    else:
        filter_mode = "all"
        rows = all_rows

    total_items = len(rows)
    total_pages = max(1, (total_items + PAGE_SIZE - 1) // PAGE_SIZE)
    page = max(0, min(page, total_pages - 1))
    start_idx = page * PAGE_SIZE
    page_rows = rows[start_idx : start_idx + PAGE_SIZE]

    now_ts = int(time.time())
    lines = [
        f"📋 <b>DANH SÁCH CANH ({total_items} mục • Trang {page + 1}/{total_pages})</b>\n"
        "━━━━━━━━━━━━━━━━━━"
    ]

    if not page_rows:
        lines.append("<i>Không có UID nào trong mục lọc này.</i>")

    for idx, (uid, fb_name, note, price, status, added_at, updated_at, created_ts) in enumerate(page_rows, start_idx + 1):
        icon = "🟢" if status == "LIVE" else "🔴"
        dur_str = format_duration(now_ts - int(created_ts or now_ts))
        _, trans_info = unpack_updated_info(updated_at, added_at)
        safe_fb_name = html_escape(str(fb_name or "None"))
        safe_note = html_escape(str(note))
        safe_price = html_escape(str(price))

        lines.append(
            f"<b>#{idx}</b> {icon} <a href='https://facebook.com/{uid}'>{uid}</a> • 💰 <code>{safe_price}</code>\n"
            f"├ 👤 Tên FB: <code>{safe_fb_name}</code>\n"
            f"└ 📝 {safe_note} | ⏳ <code>{dur_str}</code> | 🔄 <i>{html_escape(trans_info)}</i>"
        )

    kb = InlineKeyboardBuilder()
    kb.button(
        text=f"{'✅ ' if filter_mode == 'all' else ''}Tất cả ({len(all_rows)})",
        callback_data="lf_all_0"
    )
    kb.button(
        text=f"{'✅ ' if filter_mode == 'LIVE' else ''}🟢 LIVE ({live_total})",
        callback_data="lf_LIVE_0"
    )
    kb.button(
        text=f"{'✅ ' if filter_mode == 'DIE' else ''}🔴 DIE ({die_total})",
        callback_data="lf_DIE_0"
    )

    for idx, (uid, *_) in enumerate(page_rows, start_idx + 1):
        kb.button(text=f"🗑 #{idx}", callback_data=f"del_{uid}_{filter_mode}_{page}")

    nav_cnt = 0
    if page > 0:
        kb.button(text="⬅️ Trước", callback_data=f"lf_{filter_mode}_{page - 1}")
        nav_cnt += 1
    if page < total_pages - 1:
        kb.button(text="Sau ➡️", callback_data=f"lf_{filter_mode}_{page + 1}")
        nav_cnt += 1

    kb.button(text="📥 Xuất Backup", callback_data="export_my_backup")
    kb.button(text="🗑 Xóa hết", callback_data="clear_all")
    kb.button(text="🏠 Về trang chủ", callback_data="menu_home")

    del_count = len(page_rows)
    del_rows = [3] * (del_count // 3) + ([del_count % 3] if del_count % 3 else [])
    layout = [3] + del_rows
    if nav_cnt > 0:
        layout.append(nav_cnt)
    layout.extend([2, 1])
    kb.adjust(*layout)

    await safe_edit_text(call.message, "\n".join(lines), reply_markup=kb.as_markup())
    await call.answer()

@dp.callback_query(F.data == "menu_list")
async def cb_list(call: types.CallbackQuery):
    await render_uid_list_page(call, page=0, filter_mode="all")

@dp.callback_query(F.data.startswith("lf_"))
async def cb_list_filter_page(call: types.CallbackQuery):
    parts = call.data.split("_")
    f_mode = parts[1] if len(parts) > 1 else "all"
    page = int(parts[2]) if len(parts) > 2 and parts[2].isdigit() else 0
    await render_uid_list_page(call, page=page, filter_mode=f_mode)

@dp.callback_query(F.data.startswith("del_"))
async def cb_delete_uid(call: types.CallbackQuery):
    if not is_authorized(call.from_user.id):
        return
    parts = call.data.split("_")
    uid = parts[1] if len(parts) > 1 else ""
    f_mode = parts[2] if len(parts) > 2 else "all"
    page = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 0

    await asyncio.to_thread(db_remove_uid, call.from_user.id, uid)
    await call.answer(f"🗑 Đã xóa {uid}")
    await render_uid_list_page(call, page=page, filter_mode=f_mode)

@dp.callback_query(F.data == "clear_all")
async def cb_clear_all(call: types.CallbackQuery, state: FSMContext):
    if not is_authorized(call.from_user.id):
        return
    await asyncio.to_thread(db_clear_user_uids, call.from_user.id)
    await call.answer("🗑 Đã xóa toàn bộ danh sách!", show_alert=True)
    await cb_home(call, state)

@dp.callback_query(F.data == "export_my_backup")
async def cb_export_my_backup(call: types.CallbackQuery):
    uid_user = call.from_user.id
    rows = db_get_user_uids(uid_user)
    if not rows:
        return await call.answer("📭 Danh sách trống!", show_alert=True)

    backup_bytes = build_backup_file_content(uid_user, rows)
    date_tag = datetime.now(VN_TZ).strftime("%d_%m_%Y")
    file_obj = BufferedInputFile(file=backup_bytes, filename=f"Backup_UID_{uid_user}_{date_tag}.txt")
    await call.message.answer_document(
        document=file_obj,
        caption=f"📁 <b>File Backup {len(rows)} UID đang canh của bạn.</b>",
        parse_mode="HTML"
    )
    await call.answer("✅ Đã xuất Backup!")

# ============================================================
# TÁCH UID & CHECK NHANH LIVE/DIE
# ============================================================

@dp.callback_query(F.data == "menu_extract")
async def cb_extract(call: types.CallbackQuery, state: FSMContext):
    if not is_authorized(call.from_user.id):
        return
    await state.set_state(Form.waiting_for_extract)
    await safe_edit_text(
        call.message,
        "🔗 <b>TÁCH UID TỪ LINK FB</b>\nGửi 1 hoặc nhiều Link Facebook (tối đa 15 link):",
        reply_markup=back_home_kb()
    )
    await call.answer()

async def run_extract_and_reply(message: types.Message, urls: List[str]):
    wait_msg = await message.answer(f"⚡ <i>Đang tách đồng thời {len(urls)} link...</i>", parse_mode="HTML")
    t0 = time.perf_counter()
    raw_results = await asyncio.gather(*(get_uid_async(u) for u in urls), return_exceptions=True)
    results = [
        r if isinstance(r, dict) else {"url": u, "uid": None, "fb_name": None, "resolved_url": "", "success": False, "error": "Lỗi xử lý"}
        for u, r in zip(urls, raw_results)
    ]

    session = await get_http_session()
    live_tasks = [
        check_fb_uid(session, str(r["uid"])) if r.get("success") and str(r.get("uid", "")).isdigit()
        else asyncio.sleep(0, result="N/A")
        for r in results
    ]
    name_tasks = [
        asyncio.sleep(0, result=r.get("fb_name"))
        if (r.get("fb_name") and r.get("fb_name") != "None" and not str(r.get("fb_name")).startswith("@"))
        else (
            fetch_fb_name_async(session, str(r["uid"]), hint_url=r.get("resolved_url", ""))
            if r.get("success") and str(r.get("uid", "")).isdigit()
            else asyncio.sleep(0, result="None")
        )
        for r in results
    ]
    raw_statuses, raw_names = await asyncio.gather(
        asyncio.gather(*live_tasks, return_exceptions=True),
        asyncio.gather(*name_tasks, return_exceptions=True)
    )
    statuses = [s if isinstance(s, str) else "N/A" for s in raw_statuses]
    fetched_names = [n if isinstance(n, str) else "None" for n in raw_names]

    total_time = round(time.perf_counter() - t0, 2)
    out = [f"🔗 <b>KẾT QUẢ TÁCH UID ({total_time}s)</b>\n━━━━━━━━━━━━━━━━━━"]
    kb = InlineKeyboardBuilder()

    for idx, (res, st, f_name) in enumerate(zip(results, statuses, fetched_names), 1):
        safe_url = html_escape(str(res.get("url", "")))
        if res.get("success"):
            uid = str(res["uid"])
            fb_name = f_name if (f_name and f_name != "None") else res.get("fb_name")
            name_part = f" • 👤 <code>{html_escape(fb_name)}</code>" if (fb_name and fb_name != "None") else ""
            st_badge = "🟢 LIVE" if st == "LIVE" else ("🔴 DIE" if st == "DIE" else "⚪ N/A")
            already_in = db_get_single_uid(message.from_user.id, uid) is not None
            dup_tag = " <i>(Đã có)</i>" if already_in else ""
            out.append(f"<b>#{idx}</b> <code>{html_escape(uid)}</code> • <b>{st_badge}</b>{name_part}{dup_tag} (<a href='{safe_url}'>Link</a>)")
            if uid.isdigit():
                btn_lbl = f"✏️ #{idx} (Đã có)" if already_in else f"➕ Canh #{idx}"
                kb.button(text=btn_lbl, callback_data=f"quickadd_{uid}")
        else:
            out.append(f"<b>#{idx}</b> ❌ <a href='{safe_url}'>Lỗi</a>: <i>{html_escape(str(res.get('error', 'Lỗi')))}</i>")

    kb.button(text="🏠 Về trang chủ", callback_data="menu_home")
    kb.adjust(3, 1)
    await safe_edit_text(wait_msg, "\n".join(out), reply_markup=kb.as_markup())

@dp.message(Form.waiting_for_extract)
async def process_extract(message: types.Message, state: FSMContext):
    if not is_authorized(message.from_user.id):
        return
    urls = extract_urls(message.text or "")
    if not urls:
        return await message.answer("⚠️ Không tìm thấy Link FB hợp lệ!", reply_markup=back_home_kb())
    await state.clear()
    await run_extract_and_reply(message, urls[:MAX_URLS])

@dp.callback_query(F.data.startswith("quickadd_"))
async def cb_quick_add(call: types.CallbackQuery, state: FSMContext):
    if not is_authorized(call.from_user.id):
        return
    uid = call.data.replace("quickadd_", "")
    await call.answer()
    await start_interactive_uid_wizard(call.message, state, uid, user_id=call.from_user.id)

@dp.callback_query(F.data == "menu_quick")
async def cb_quick(call: types.CallbackQuery, state: FSMContext):
    if not is_authorized(call.from_user.id):
        return
    await state.set_state(Form.waiting_for_quick_check)
    await safe_edit_text(
        call.message,
        f"⚡ <b>CHECK NHANH LIVE / DIE (Tối đa {MAX_QUICK_CHECK} UID)</b>\n"
        "Gửi danh sách UID/Link FB (mỗi dòng 1 mục) hoặc <b>gửi trực tiếp file .txt</b>:",
        reply_markup=back_home_kb()
    )
    await call.answer()

@dp.message(Form.waiting_for_quick_check)
async def process_quick_check(message: types.Message, state: FSMContext):
    if not is_authorized(message.from_user.id):
        return

    raw_input_text = ""
    if message.document:
        doc = message.document
        if doc.file_size and doc.file_size > 1024 * 1024:
            return await message.answer("⚠️ File quá lớn (tối đa 1MB)!", reply_markup=back_home_kb())
        buf = io.BytesIO()
        try:
            await bot.download(doc, destination=buf)
            raw_input_text = buf.getvalue().decode("utf-8-sig", errors="ignore")
        except Exception:
            return await message.answer("⚠️ Không đọc được nội dung file!", reply_markup=back_home_kb())
    else:
        raw_input_text = message.text or ""

    items = parse_targets_from_text(raw_input_text, max_items=MAX_QUICK_CHECK)
    if not items:
        return await message.answer("⚠️ Không có dữ liệu hợp lệ!", reply_markup=back_home_kb())

    wait_msg = await message.answer(f"⚡ <i>Đang kiểm tra {len(items)} mục...</i>", parse_mode="HTML")
    t0 = time.perf_counter()

    # Tách nhanh UID số thuần (không tốn request mạng) và chỉ bóc tách HTML với link cần tách
    uids: List[str] = []
    seen_uids = set()
    links_to_extract: List[str] = []
    for raw, _, _ in items:
        rc = str(raw or "").strip()
        if rc.isdigit():
            if rc not in seen_uids:
                seen_uids.add(rc)
                uids.append(rc)
        else:
            direct = extract_uid_from_url_pattern(normalize_url(rc)) if "/share/" not in rc.lower() else None
            if direct and direct.isdigit():
                if direct not in seen_uids:
                    seen_uids.add(direct)
                    uids.append(direct)
            elif len(links_to_extract) < MAX_URLS:
                links_to_extract.append(rc)

    if links_to_extract:
        raw_ext = await asyncio.gather(*(get_uid_async(raw) for raw in links_to_extract), return_exceptions=True)
        for r in raw_ext:
            if isinstance(r, dict) and r.get("success") and str(r.get("uid", "")).isdigit():
                u = str(r["uid"])
                if u not in seen_uids:
                    seen_uids.add(u)
                    uids.append(u)

    if not uids:
        await state.clear()
        return await safe_edit_text(wait_msg, "❌ <b>Không tìm thấy UID hợp lệ nào!</b>", reply_markup=main_menu_kb(message.from_user.id))

    session = await get_http_session()
    last_prog_ts = time.time()

    async def _on_progress(done_n: int, total_n: int):
        nonlocal last_prog_ts
        now_p = time.time()
        if total_n >= 100 and now_p - last_prog_ts >= 3.0:
            last_prog_ts = now_p
            pct = int(done_n * 100 / total_n)
            try:
                await wait_msg.edit_text(
                    f"⚡ <i>Đang kiểm tra {done_n}/{total_n} UID ({pct}%)...</i>",
                    parse_mode="HTML"
                )
            except Exception:
                pass

    batch_timeout = max(45.0, min(240.0, len(uids) * 0.45))
    status_map = await check_uids_batch(
        session,
        uids,
        timeout=batch_timeout,
        retry_errors=True,
        progress_cb=_on_progress
    )

    elapsed_s = round(time.perf_counter() - t0, 2)
    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    live_list = [u for u in uids if status_map.get(u) == "LIVE"]
    die_list = [u for u in uids if status_map.get(u) == "DIE"]
    err_list = [u for u in uids if status_map.get(u) not in ("LIVE", "DIE")]

    await state.clear()

    if len(uids) <= 80:
        err_block = (
            f"\n\n⚪ <b>LỖI MẠNG ({len(err_list)}):</b>\n" + "\n".join(f"<code>{u}</code>" for u in err_list)
            if err_list else ""
        )
        res_text = (
            f"⚡ <b>KẾT QUẢ CHECK ({elapsed_ms}ms)</b>\n"
            "━━━━━━━━━━━━━━━━━━\n"
            f"🟢 <b>LIVE ({len(live_list)}):</b>\n"
            + ("\n".join(f"<code>{u}</code>" for u in live_list) or "<i>Trống</i>") + "\n\n"
            f"🔴 <b>DIE ({len(die_list)}):</b>\n"
            + ("\n".join(f"<code>{u}</code>" for u in die_list) or "<i>Trống</i>")
            + err_block
        )
        await safe_edit_text(wait_msg, res_text, reply_markup=main_menu_kb(message.from_user.id))
    else:
        summary_text = (
            f"⚡ <b>KẾT QUẢ CHECK {len(uids)} UID ({elapsed_s}s)</b>\n"
            "━━━━━━━━━━━━━━━━━━\n"
            f"🟢 <b>LIVE:</b> <code>{len(live_list)}</code>\n"
            f"🔴 <b>DIE:</b> <code>{len(die_list)}</code>"
            + (f"\n⚪ <b>LỖI MẠNG:</b> <code>{len(err_list)}</code>" if err_list else "")
            + "\n━━━━━━━━━━━━━━━━━━\n"
            "📁 <i>Danh sách đầy đủ đã được xuất ra file .txt đính kèm bên dưới!</i>"
        )
        await safe_edit_text(wait_msg, summary_text, reply_markup=main_menu_kb(message.from_user.id))

        file_lines = [
            f"=== KẾT QUẢ CHECK {len(uids)} UID ({elapsed_s}s) - {get_now_full_str()} ===",
            f"LIVE: {len(live_list)} | DIE: {len(die_list)}" + (f" | ERROR: {len(err_list)}" if err_list else ""),
            "",
            f"--- [LIVE ({len(live_list)})] ---",
            *live_list,
            "",
            f"--- [DIE ({len(die_list)})] ---",
            *die_list,
        ]
        if err_list:
            file_lines.extend(["", f"--- [ERROR ({len(err_list)})] ---", *err_list])
        out_bytes = "\n".join(file_lines).encode("utf-8-sig")
        date_tag = datetime.now(VN_TZ).strftime("%d_%m_%Y_%H%M")
        file_obj = BufferedInputFile(file=out_bytes, filename=f"Check_{len(uids)}UID_{date_tag}.txt")
        try:
            await message.answer_document(
                document=file_obj,
                caption=f"📁 <b>Kết quả check {len(uids)} UID</b> (🟢 {len(live_list)} LIVE | 🔴 {len(die_list)} DIE)",
                parse_mode="HTML"
            )
        except Exception:
            pass
    gc.collect()

@dp.callback_query(F.data == "menu_speed")
async def cb_speed(call: types.CallbackQuery):
    if not is_authorized(call.from_user.id):
        return
    kb = InlineKeyboardBuilder()
    for sec in [1.0, 2.0, 5.0, 10.0, 15.0, 30.0]:
        active = " ✅" if scan_config["interval"] == sec else ""
        kb.button(text=f"⚡ {sec}s{active}", callback_data=f"set_speed_{sec}")
    kb.button(text="🏠 Về trang chủ", callback_data="menu_home")
    kb.adjust(3, 3, 1)

    await safe_edit_text(
        call.message,
        f"⚙️ <b>TỐC ĐỘ QUÉT REALTIME:</b> <code>{scan_config['interval']}s / vòng</code>",
        reply_markup=kb.as_markup()
    )
    await call.answer()

@dp.callback_query(F.data.startswith("set_speed_"))
async def cb_set_speed(call: types.CallbackQuery):
    if not is_admin(call.from_user.id):
        return await call.answer("⛔ Chỉ Admin mới chỉnh được tốc độ!", show_alert=True)
    scan_config["interval"] = float(call.data.replace("set_speed_", ""))
    await cb_speed(call)

# ============================================================
# TỰ ĐỘNG BẮT LINK / UID NGAY TẠI KHUNG CHAT
# ============================================================

@dp.message(F.text)
async def auto_detect_links_in_chat(message: types.Message, state: FSMContext):
    await register_bot_user_fast(message.from_user)
    uid_user = message.from_user.id
    if not is_authorized(uid_user):
        return await message.answer(deny_text(uid_user), parse_mode="HTML", reply_markup=unauthorized_kb(uid_user))

    raw_text = (message.text or "").strip()
    if not raw_text:
        return

    lines = [l.strip() for l in raw_text.splitlines() if l.strip()]
    if "|" in raw_text:
        return await process_batch_add_items(message, state, parse_targets_from_text(raw_text, max_items=MAX_BATCH_ADD))

    urls = extract_urls(raw_text)
    if len(lines) == 1 and (raw_text.isdigit() or len(urls) == 1 or is_facebook_url(normalize_url(raw_text))):
        target = urls[0] if len(urls) == 1 else raw_text
        return await start_interactive_uid_wizard(message, state, target, user_id=uid_user)

    if len(urls) > 1:
        return await run_extract_and_reply(message, urls[:MAX_URLS])

# ============================================================
# LUỒNG NGẦM: QUÉT BỔ SUNG TÊN FB & CANH 24/7
# ============================================================

async def sync_existing_fb_names_once():
    try:
        await asyncio.sleep(2)
        now = time.time()
        if len(_name_fail_cooldown) > 2000:
            _name_fail_cooldown.clear()

        all_items = db_get_all_uids()
        missing_live_uids = list({
            str(item[1]) for item in all_items
            if item[5] == "LIVE"
            and (not item[2] or str(item[2]).strip() == "None" or str(item[2]).startswith("@"))
            and now >= _name_fail_cooldown.get(str(item[1]), 0.0)
        })
        if not missing_live_uids:
            return

        # Giới hạn tối đa 30 UID mỗi lượt chạy nền để không nghẽn RAM/CPU/Proxy khi có 500-1000 UID
        target_uids = missing_live_uids[:30]
        print(f"[+] Đang tự động quét bổ sung Tên FB cho {len(target_uids)}/{len(missing_live_uids)} UID LIVE...", flush=True)
        session = await get_http_session()
        uid_to_name = {}
        batch_size = 5
        for i in range(0, len(target_uids), batch_size):
            chunk = target_uids[i : i + batch_size]
            fetched_names = await asyncio.gather(
                *(fetch_fb_name_async(session, u) for u in chunk),
                return_exceptions=True
            )
            for u, name in zip(chunk, fetched_names):
                if isinstance(name, str) and name and name != "None":
                    uid_to_name[u] = name
                    _name_fail_cooldown.pop(u, None)
                else:
                    _name_fail_cooldown[u] = time.time() + 43200  # 12 giờ sau mới thử lại UID lấy tên lỗi
            await asyncio.sleep(0.5)

        if uid_to_name:
            await asyncio.to_thread(db_bulk_update_fb_names, uid_to_name)
            print(f"[+] Đã cập nhật Tên FB cho {len(uid_to_name)}/{len(target_uids)} UID!", flush=True)
    except asyncio.CancelledError:
        raise
    except Exception as e:
        print(f"[!] Lỗi sync_existing_fb_names_once: {e}", flush=True)
    finally:
        gc.collect()

async def send_alerts_paced(alerts: List[tuple[int, str, str]]):
    if not alerts:
        return
    last_sent_per_user: dict[int, float] = {}
    for target_uid, alert_html, fb_uid in alerts:
        now_s = time.time()
        prev_s = last_sent_per_user.get(target_uid, 0.0)
        if now_s - prev_s < 0.35:
            await asyncio.sleep(0.35 - (now_s - prev_s))
        try:
            await bot.send_message(
                target_uid,
                alert_html,
                parse_mode="HTML",
                disable_web_page_preview=True,
                reply_markup=alert_action_kb(fb_uid, is_watching=True)
            )
            last_sent_per_user[target_uid] = time.time()
            await asyncio.sleep(0.05)
        except Exception as e:
            retry_after = getattr(e, "retry_after", None)
            if retry_after:
                await asyncio.sleep(min(float(retry_after) + 0.5, 10.0))
                try:
                    await bot.send_message(
                        target_uid,
                        alert_html,
                        parse_mode="HTML",
                        disable_web_page_preview=True,
                        reply_markup=alert_action_kb(fb_uid, is_watching=True)
                    )
                    last_sent_per_user[target_uid] = time.time()
                except Exception:
                    pass

async def auto_sync_proxies_loop():
    try:
        if scan_config["use_proxy"]:
            await fetch_webshare_proxies(verify_live=True)
    except asyncio.CancelledError:
        raise
    except Exception as e:
        print(f"[!] Lỗi tải proxy lúc khởi động: {e}", flush=True)

    name_task = asyncio.create_task(sync_existing_fb_names_once())
    last_name_sync = time.time()
    while True:
        try:
            await asyncio.sleep(1800)
            if scan_config["use_proxy"]:
                await fetch_webshare_proxies(verify_live=True)
            if time.time() - last_name_sync >= 7200:
                if name_task.done():
                    await sync_existing_fb_names_once()
                    last_name_sync = time.time()
            gc.collect()
        except asyncio.CancelledError:
            if not name_task.done():
                name_task.cancel()
            raise
        except Exception as e:
            print(f"[!] Lỗi auto_sync_proxies_loop: {e}", flush=True)
            await asyncio.sleep(10)

async def realtime_monitor_loop():
    while True:
        try:
            session = await get_http_session()
            t0 = time.perf_counter()
            all_items = db_get_all_uids()

            if all_items:
                unique_uids = list({item[1] for item in all_items})
                scan_timeout = max(60.0, min(300.0, len(unique_uids) * 0.45))

                async def _heartbeat(done_n: int, total_n: int):
                    if done_n % 100 == 0:
                        scan_config["last_scan_ts"] = time.time()

                status_map = await check_uids_batch(
                    session,
                    unique_uids,
                    timeout=scan_timeout,
                    retry_errors=False,
                    progress_cb=_heartbeat
                )

                scan_config["last_latency_ms"] = int((time.perf_counter() - t0) * 1000)
                scan_config["total_scans"] += 1
                scan_config["last_scan_ts"] = time.time()

                changed_candidates = [
                    item for item in all_items
                    if status_map.get(item[1], "ERROR") in ("LIVE", "DIE")
                    and status_map.get(item[1]) != item[5]
                ]

                if changed_candidates:
                    await asyncio.sleep(0.15)
                    confirm_uids = list({item[1] for item in changed_candidates})
                    confirm_timeout = max(30.0, min(120.0, len(confirm_uids) * 0.8))
                    confirm_map = await check_uids_batch(
                        session,
                        confirm_uids,
                        timeout=confirm_timeout,
                        retry_errors=True
                    )

                    # Tối đa lấy tên ngay cho 15 UID/vòng để không làm trễ thông báo khi biến động hàng loạt
                    uids_need_name = list({
                        item[1] for item in changed_candidates
                        if confirm_map.get(item[1]) == "LIVE"
                        and (not item[2] or str(item[2]).strip() == "None" or str(item[2]).startswith("@"))
                    })[:15]
                    if uids_need_name:
                        try:
                            raw_names = await asyncio.wait_for(
                                asyncio.gather(
                                    *(fetch_fb_name_async(session, u) for u in uids_need_name),
                                    return_exceptions=True
                                ),
                                timeout=25.0
                            )
                            new_name_map = {
                                u: (n if isinstance(n, str) else "None")
                                for u, n in zip(uids_need_name, raw_names)
                            }
                        except asyncio.TimeoutError:
                            new_name_map = {}
                    else:
                        new_name_map = {}

                    db_updates = []
                    alerts_to_send: List[tuple[int, str, str]] = []
                    now_ts = int(time.time())
                    changed_str = get_now_full_str()

                    for user_id, uid, fb_name, note, price, old_status, added_at, updated_at, created_ts in changed_candidates:
                        new_status = status_map.get(uid)
                        if confirm_map.get(uid) == new_status:
                            prev_change_ts = parse_vn_time_str(updated_at) or int(created_ts or now_ts)
                            transition_dur_str = format_duration(now_ts - prev_change_ts)
                            total_dur_str = format_duration(now_ts - int(created_ts or now_ts))

                            trans_label = f"{old_status}➔{new_status} sau {transition_dur_str}"
                            updated_record_str = f"{changed_str} | {trans_label}"
                            added_display = added_at if added_at else changed_str

                            current_fb_name = str(fb_name or "None").strip()
                            if new_status == "LIVE" and (current_fb_name == "None" or current_fb_name.startswith("@")):
                                fetched = new_name_map.get(uid, "None")
                                if fetched and fetched != "None":
                                    current_fb_name = fetched

                            safe_fb_name = html_escape(current_fb_name)
                            safe_note = html_escape(str(note))
                            safe_price = html_escape(str(price))

                            db_updates.append((int(user_id), uid, new_status, updated_record_str, current_fb_name))

                            if new_status == "DIE":
                                alert = (
                                    "🚨 <b>TÀI KHOẢN VỪA DIE!</b>\n"
                                    "━━━━━━━━━━━━━━━━━━\n"
                                    f"🆔 <b>UID:</b> <code>{uid}</code>\n"
                                    f"👤 <b>Tên FB:</b> <code>{safe_fb_name}</code>\n"
                                    f"📝 <b>Ghi chú:</b> {safe_note} | 💰 <b>Giá:</b> <code>{safe_price}</code>\n"
                                    f"🔄 <b>Biến động:</b> 🟢 LIVE ➔ 🔴 <b>DIE</b>\n"
                                    f"⚡ <b>Thời gian chuyển TT:</b> <code>{transition_dur_str}</code> <i>(Từ LIVE sang DIE)</i>\n"
                                    "━━━━━━━━━━━━━━━━━━\n"
                                    f"📅 <b>Thêm lúc:</b> <code>{added_display}</code>\n"
                                    f"⏰ <b>DIE lúc:</b> <code>{changed_str}</code>\n"
                                    f"⏳ <b>Tổng đã canh:</b> <code>{total_dur_str}</code>"
                                )
                            else:
                                alert = (
                                    "🎉 <b>TÀI KHOẢN ĐÃ LIVE TRỞ LẠI!</b>\n"
                                    "━━━━━━━━━━━━━━━━━━\n"
                                    f"🆔 <b>UID:</b> <code>{uid}</code>\n"
                                    f"👤 <b>Tên FB:</b> <code>{safe_fb_name}</code>\n"
                                    f"📝 <b>Ghi chú:</b> {safe_note} | 💰 <b>Giá:</b> <code>{safe_price}</code>\n"
                                    f"🔄 <b>Biến động:</b> 🔴 DIE ➔ 🟢 <b>LIVE</b>\n"
                                    f"⚡ <b>Thời gian chuyển TT:</b> <code>{transition_dur_str}</code> <i>(Từ DIE sang LIVE)</i>\n"
                                    "━━━━━━━━━━━━━━━━━━\n"
                                    f"📅 <b>Thêm lúc:</b> <code>{added_display}</code>\n"
                                    f"⏰ <b>LIVE lúc:</b> <code>{changed_str}</code>\n"
                                    f"⏳ <b>Tổng đã canh:</b> <code>{total_dur_str}</code>"
                                )

                            alerts_to_send.append((int(user_id), alert, uid))

                    if db_updates:
                        await asyncio.to_thread(db_update_statuses_batch, db_updates)

                    if alerts_to_send:
                        await send_alerts_paced(alerts_to_send)

                # Dọn rác bộ nhớ định kỳ khi quét số lượng lớn để giữ RAM ổn định dưới 512MB trên Render Free
                if (len(unique_uids) >= 300 and scan_config["total_scans"] % 10 == 0) or (scan_config["total_scans"] % 50 == 0):
                    gc.collect()
            else:
                scan_config["last_scan_ts"] = time.time()

            if proxy_sources.get("dirty"):
                await asyncio.to_thread(save_proxy_sources_to_db)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            print(f"[!] Lỗi trong realtime_monitor_loop: {e}", flush=True)
            await asyncio.sleep(2.0)

        await asyncio.sleep(scan_config["interval"])

async def handle_ping(request):
    now = time.time()
    scan_age = int(now - scan_config.get("last_scan_ts", now))
    direct_st = (
        f"Cooldown({int(direct_ip_state['cooldown_until'] - now)}s)"
        if direct_ip_state["cooldown_until"] > now else "OK"
    )
    return web.Response(
        text=(
            f"OK - Scans: {scan_config['total_scans']} - "
            f"ScanAge: {scan_age}s - "
            f"UIDs: {len(ram_cache['watched_uids'])} - "
            f"DirectIP: {direct_st} - "
            f"APIs: {len(proxy_sources['api_urls'])} - "
            f"Proxies: {len(webshare_proxies)}+{len(live_proxies)}"
        )
    )

async def keep_vps_awake() -> web.AppRunner:
    app = web.Application()
    app.router.add_get("/", handle_ping)
    runner = web.AppRunner(app)
    await runner.setup()
    site = web.TCPSite(runner, "0.0.0.0", PORT)
    await site.start()
    return runner

async def main():
    runner = await keep_vps_awake()
    await asyncio.to_thread(init_db)
    await get_http_session()
    print(
        f"[+] Bot khởi động tại cổng {PORT} | "
        f"Đã nạp {len(ram_cache['watched_uids'])} UID & {len(proxy_sources['api_urls'])} API Proxy...",
        flush=True
    )
    for attempt in range(3):
        try:
            await bot.delete_webhook(drop_pending_updates=False)
            break
        except Exception as e:
            print(f"[!] Lỗi delete_webhook (lần {attempt + 1}/3): {e}", flush=True)
            await asyncio.sleep(2)

    bg_tasks = [
        asyncio.create_task(auto_sync_proxies_loop()),
        asyncio.create_task(realtime_monitor_loop()),
    ]
    try:
        while True:
            try:
                await dp.start_polling(bot, polling_timeout=15)
                break
            except (asyncio.CancelledError, KeyboardInterrupt):
                break
            except Exception as e:
                print(f"[!] Lỗi polling Telegram, tự thử lại sau 5s: {e}", flush=True)
                await asyncio.sleep(5)
    finally:
        for t in bg_tasks:
            t.cancel()
        await asyncio.gather(*bg_tasks, return_exceptions=True)
        await runner.cleanup()
        if http_session and not http_session.closed:
            await http_session.close()
        if global_connector and not global_connector.closed:
            await global_connector.close()
        await bot.session.close()

if __name__ == "__main__":
    asyncio.run(main())
