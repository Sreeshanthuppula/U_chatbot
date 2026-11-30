"""
WhatsApp Assignment Bot - Full Desktop Application
===================================================
Three-panel GUI that monitors a WhatsApp group in the background:
  Panel 1  — Exam / Test Detector  : keywords → AI topic analysis
  Panel 2  — Assignment Solver     : keywords → AI solves, saves to space
  Panel 3  — File Manager          : browses every saved assignment folder

Security  : PBKDF2-HMAC-SHA256 (260 k iterations) + random 128-bit salt
WhatsApp  : Selenium + ChromeDriver on WhatsApp Web (one group only)
AI        : Google Gemini (google-genai SDK or legacy google-generativeai)
GUI       : Tkinter (stdlib — no extra install)
Tray      : pystray + Pillow (optional — gracefully disabled if absent)

Run:
    pip install -r requirements.txt
    python test.py
"""

# ── Standard library ──────────────────────────────────────────────────────────
import os
import sys
import json
import time
import uuid
import hashlib
import hmac
import threading
import datetime
import tempfile
import subprocess
import re
import queue
import logging
from pathlib import Path
from dataclasses import dataclass, asdict
from typing import List, Dict, Optional
import tkinter as tk
from tkinter import ttk, messagebox, scrolledtext, filedialog

# ── Project root ──────────────────────────────────────────────────────────────
SCRIPT_DIR    = Path(__file__).resolve().parent
SPACES_DIR    = SCRIPT_DIR / "assignment_spaces"
SPACES_DIR.mkdir(parents=True, exist_ok=True)
SETTINGS_FILE = SCRIPT_DIR / "settings.json"

# ── Logging: safe path that works even when script dir is read-only ───────────
def _safe_log_path() -> Path:
    """Return a writable path for the log file."""
    for candidate in [
        SCRIPT_DIR / "bot.log",
        Path(tempfile.gettempdir()) / "wa_assignment_bot" / "bot.log",
        Path.home() / ".wa_assignment_bot" / "bot.log",
    ]:
        try:
            candidate.parent.mkdir(parents=True, exist_ok=True)
            candidate.touch(exist_ok=True)
            return candidate
        except (PermissionError, OSError):
            continue
    return Path(tempfile.gettempdir()) / "wa_bot.log"

LOG_FILE = _safe_log_path()

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    handlers=[
        logging.FileHandler(LOG_FILE, encoding="utf-8"),
        logging.StreamHandler(sys.stdout),
    ],
)
log = logging.getLogger("WABot")
log.info(f"[Boot] Log file: {LOG_FILE}")

# ── Load .env if present ──────────────────────────────────────────────────────
def _load_env(env_file: Optional[Path] = None) -> None:
    env_file = env_file or SCRIPT_DIR / ".env"
    if not env_file.is_file():
        return
    try:
        with open(env_file, "r", encoding="utf-8") as f:
            for raw in f:
                line = raw.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                k, v = line.split("=", 1)
                k = k.strip(); v = v.strip().strip("'\"")
                if k and k not in os.environ:
                    os.environ[k] = v
    except Exception:
        pass

_load_env()

# ── Optional dependency checks ────────────────────────────────────────────────
try:
    from plyer import notification as _plyer_notification
    PLYER_OK = True
except ImportError:
    PLYER_OK = False

try:
    import pystray
    from PIL import Image as PilImage, ImageDraw as PilDraw
    TRAY_OK = True
except ImportError:
    TRAY_OK = False

try:
    from selenium import webdriver
    from selenium.webdriver.common.by import By
    from selenium.webdriver.common.keys import Keys as SeleniumKeys
    from selenium.webdriver.support.ui import WebDriverWait
    from selenium.webdriver.support import expected_conditions as EC
    from selenium.webdriver.chrome.options import Options as ChromeOptions
    from selenium.common.exceptions import (
        TimeoutException, NoSuchElementException, WebDriverException,
        StaleElementReferenceException,
    )
    SELENIUM_OK = True
except ImportError:
    SELENIUM_OK = False

# ── Gemini SDK detection ───────────────────────────────────────────────────────
GENAI_SDK    = None
genai        = None   # type: ignore[assignment]
genai_types  = None   # type: ignore[assignment]
legacy_genai = None   # type: ignore[assignment]

try:
    from google import genai as _genai_mod
    from google.genai import types as _genai_types
    genai       = _genai_mod
    genai_types = _genai_types
    GENAI_SDK   = "google-genai"
except ImportError:
    try:
        import google.generativeai as _legacy_mod
        legacy_genai = _legacy_mod
        GENAI_SDK    = "google-generativeai"
    except ImportError:
        GENAI_SDK = None


# =============================================================================
# SECTION A — SECURITY & AUTHENTICATION
# =============================================================================

EXAM_KEYWORDS = {
    "exam", "test", "quiz", "midterm", "finals", "final", "viva",
    "mock", "trial", "assessment", "semester",
}
ASSIGNMENT_KEYWORDS = {
    "assignment", "homework", "hw", "task", "project",
    "submission", "solve", "question", "problem", "pset",
    "exercise", "worksheet",
}


class SecurityError(Exception):
    pass


def _pbkdf2_hash(password: str, salt: str) -> str:
    """PBKDF2-HMAC-SHA256 — 260 000 iterations (OWASP 2024 guidance)."""
    dk = hashlib.pbkdf2_hmac(
        "sha256",
        password.encode("utf-8"),
        salt.encode("utf-8"),
        iterations=260_000,
    )
    return dk.hex()


def _safe_compare(a: str, b: str) -> bool:
    """Constant-time string comparison to prevent timing attacks."""
    return hmac.compare_digest(a.encode(), b.encode())


class AccountRole:
    STUDENT_FREE = "Student (Free)"
    STUDENT_PRO  = "Student (Pro)"
    TUTOR        = "Tutor"
    ADMIN        = "Admin"
    ALL          = [STUDENT_FREE, STUDENT_PRO, TUTOR, ADMIN]


@dataclass
class UserProfile:
    username:         str
    email:            str
    role:             str  = AccountRole.STUDENT_PRO
    full_name:        str  = ""
    candidate_id:     str  = ""
    session_token:    str  = ""
    is_authenticated: bool = False
    login_at:         str  = ""

    def __post_init__(self) -> None:
        if not self.full_name:
            self.full_name = self.username.replace("_", " ").title()
        if not self.candidate_id:
            self.candidate_id = f"CAND-{self.username.upper()[:12]}"

    def to_dict(self) -> Dict:
        return asdict(self)


class AuthManager:
    """
    Credential store with PBKDF2-HMAC-SHA256 (260 k iters) + per-user random salt.
    Max 5 wrong attempts → 60-second lockout per username.
    """
    _LOCKOUT_ATTEMPTS = 5
    _LOCKOUT_SECONDS  = 60

    def __init__(self, db_path: Optional[Path] = None):
        self.db_path  = db_path or self._find_db_path()
        self.accounts: Dict[str, Dict] = {}
        self._fail_log: Dict[str, List[float]] = {}
        self._load()

    # ── internals ─────────────────────────────────────────────────────────────

    def _find_db_path(self) -> Path:
        candidates = [
            SCRIPT_DIR / "users_db.json",
            Path.home() / ".wa_assignment_bot" / "users_db.json",
            Path(tempfile.gettempdir()) / "wa_bot" / "users_db.json",
        ]
        for c in candidates:
            try:
                c.parent.mkdir(parents=True, exist_ok=True)
                probe = c.parent / f".probe_{uuid.uuid4().hex[:6]}"
                probe.write_text("ok", encoding="utf-8")
                probe.unlink(missing_ok=True)
                return c
            except (PermissionError, OSError):
                continue
        return candidates[-1]

    def _load(self) -> None:
        if self.db_path.is_file():
            try:
                with open(self.db_path, "r", encoding="utf-8") as f:
                    self.accounts = json.load(f)
                # Normalize legacy "account_type" → "role"
                for acc in self.accounts.values():
                    if "role" not in acc and "account_type" in acc:
                        acc["role"] = acc["account_type"]
                log.info(f"[Auth] Loaded {len(self.accounts)} account(s) from {self.db_path}")
                return
            except Exception as e:
                log.warning(f"[Auth] Could not read DB ({e}), seeding defaults.")
        self._seed_defaults()

    def _persist(self) -> None:
        try:
            self.db_path.parent.mkdir(parents=True, exist_ok=True)
            with open(self.db_path, "w", encoding="utf-8") as f:
                json.dump(self.accounts, f, indent=4)
        except Exception as e:
            log.warning(f"[Auth] Could not persist accounts: {e}")

    def _seed_defaults(self) -> None:
        """Pre-seed two demo accounts on first run."""
        self.accounts = {}
        self.register("admin",   "admin@wabot.local",   "Admin@2026!",   AccountRole.ADMIN)
        self.register("student", "student@wabot.local", "Student@2026!", AccountRole.STUDENT_PRO)
        log.info("[Auth] Default accounts seeded.")

    # ── lockout ───────────────────────────────────────────────────────────────

    def _is_locked(self, username: str) -> bool:
        now = time.time()
        window = [t for t in self._fail_log.get(username, [])
                  if now - t < self._LOCKOUT_SECONDS]
        self._fail_log[username] = window
        return len(window) >= self._LOCKOUT_ATTEMPTS

    def _record_fail(self, username: str) -> None:
        self._fail_log.setdefault(username, []).append(time.time())

    def _clear_fail(self, username: str) -> None:
        self._fail_log.pop(username, None)

    # ── public API ────────────────────────────────────────────────────────────

    def user_exists(self, identifier: str) -> bool:
        k = identifier.strip().lower()
        if k in self.accounts:
            return True
        return any(acc.get("email", "").lower() == k for acc in self.accounts.values())

    def register(
        self,
        username: str,
        email: str,
        password: str,
        role: str = AccountRole.STUDENT_PRO,
    ) -> "UserProfile":
        u = username.strip().lower()
        e = email.strip().lower()
        if not u or not password:
            raise SecurityError("Username and password cannot be blank.")
        if len(password) < 8:
            raise SecurityError("Password must be at least 8 characters.")
        salt = uuid.uuid4().hex          # 128-bit random salt
        self.accounts[u] = {
            "salt":          salt,
            "password_hash": _pbkdf2_hash(password, salt),
            "username":      u,
            "email":         e,
            "role":          role,
        }
        self._persist()
        token = f"TOK-{uuid.uuid4().hex[:10].upper()}"
        return UserProfile(
            username=u, email=e, role=role,
            session_token=token, is_authenticated=True,
            login_at=datetime.datetime.now().isoformat(),
        )

    def login(self, identifier: str, password: str) -> Optional["UserProfile"]:
        key = identifier.strip().lower()
        matched_name, matched_acc = None, None
        for uname, acc in self.accounts.items():
            if uname == key or acc.get("email", "").lower() == key:
                matched_name, matched_acc = uname, acc
                break
        if not matched_name:
            return None
        if self._is_locked(matched_name):
            raise SecurityError(
                f"Account locked — too many failed attempts. "
                f"Try again in {self._LOCKOUT_SECONDS} seconds."
            )
        salt     = matched_acc["salt"]
        expected = matched_acc["password_hash"]
        given    = _pbkdf2_hash(password, salt)
        if not _safe_compare(given, expected):
            self._record_fail(matched_name)
            remaining = self._LOCKOUT_ATTEMPTS - len(self._fail_log.get(matched_name, []))
            log.warning(f"[Auth] Failed login for '{matched_name}'. {remaining} attempt(s) left.")
            return None
        self._clear_fail(matched_name)
        token = f"TOK-{uuid.uuid4().hex[:10].upper()}"
        log.info(f"[Auth] Successful login: @{matched_name}")
        return UserProfile(
            username=matched_name,
            email=matched_acc.get("email", ""),
            role=matched_acc.get("role", AccountRole.STUDENT_PRO),
            session_token=token,
            is_authenticated=True,
            login_at=datetime.datetime.now().isoformat(),
        )

    def change_password(self, username: str, old_pw: str, new_pw: str) -> bool:
        profile = self.login(username, old_pw)
        if not profile:
            return False
        if len(new_pw) < 8:
            raise SecurityError("New password must be at least 8 characters.")
        new_salt = uuid.uuid4().hex
        self.accounts[username]["salt"]          = new_salt
        self.accounts[username]["password_hash"] = _pbkdf2_hash(new_pw, new_salt)
        self._persist()
        log.info(f"[Auth] Password changed for @{username}")
        return True

    def list_users(self) -> List[Dict]:
        return [
            {"username": u, "email": d.get("email", ""), "role": d.get("role", "")}
            for u, d in self.accounts.items()
        ]


# =============================================================================
# SECTION B — SETTINGS PERSISTENCE
# =============================================================================

DEFAULT_SETTINGS: Dict = {
    "group_name":       "",                    # WhatsApp group to monitor
    "gemini_api_key":   "",
    "gemini_model":     "gemini-2.0-flash",
    "poll_interval":    5,                     # seconds between AI dispatches
    "chrome_profile_dir": "",                  # leave empty → auto-managed
    "headless_browser": False,                 # False = show browser for QR scan
}


def load_settings() -> Dict:
    if SETTINGS_FILE.is_file():
        try:
            with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            return {**DEFAULT_SETTINGS, **data}
        except Exception:
            pass
    return dict(DEFAULT_SETTINGS)


def save_settings(settings: Dict) -> None:
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump(settings, f, indent=4)
        log.info("[Settings] Saved.")
    except Exception as e:
        log.warning(f"[Settings] Could not save: {e}")


# =============================================================================
# SECTION C — AI ENGINE
# =============================================================================

class AIEngine:
    """
    Thin wrapper around Google Gemini.
    Supports google-genai (new) and google-generativeai (legacy) SDKs.
    Falls back gracefully to demo mode when no API key or SDK is present.
    """

    def __init__(self, api_key: Optional[str] = None, model: str = "gemini-2.0-flash"):
        self.api_key = (
            api_key
            or os.environ.get("GEMINI_API_KEY")
            or os.environ.get("GOOGLE_API_KEY")
        ) or ""
        self.model      = model
        self._client    = None   # google-genai Client
        self._legacy    = None   # google-generativeai module
        self._init_sdk()

    def _init_sdk(self) -> None:
        if not self.api_key:
            log.info("[AI] No API key — running in demo mode.")
            return
        if GENAI_SDK == "google-genai" and genai is not None:
            try:
                self._client = genai.Client(api_key=self.api_key)
                log.info("[AI] google-genai client ready.")
            except Exception as e:
                log.warning(f"[AI] google-genai init error: {e}")
        elif GENAI_SDK == "google-generativeai" and legacy_genai is not None:
            try:
                legacy_genai.configure(api_key=self.api_key)
                self._legacy = legacy_genai
                log.info("[AI] google-generativeai client ready.")
            except Exception as e:
                log.warning(f"[AI] google-generativeai init error: {e}")
        else:
            log.info("[AI] No Gemini SDK installed — running in demo mode.")

    def _generate(self, system_prompt: str, user_prompt: str) -> str:
        # ── google-genai (preferred) ──────────────────────────────────────────
        if self._client is not None and genai_types is not None:
            try:
                resp = self._client.models.generate_content(
                    model=self.model,
                    contents=user_prompt,
                    config=genai_types.GenerateContentConfig(
                        system_instruction=system_prompt,
                        temperature=0.25,
                    ),
                )
                if resp and getattr(resp, "text", None):
                    return resp.text
                return "[AI] Empty response — content may have been filtered."
            except Exception as e:
                log.error(f"[AI] generate_content error: {e}")
                return f"[AI Error] {e}"

        # ── google-generativeai (legacy) ──────────────────────────────────────
        if self._legacy is not None:
            try:
                mdl  = self._legacy.GenerativeModel(
                    model_name=self.model,
                    system_instruction=system_prompt,
                )
                resp = mdl.generate_content(
                    user_prompt,
                    generation_config=self._legacy.GenerationConfig(temperature=0.25),
                )
                if resp and getattr(resp, "text", None):
                    return resp.text
                return "[AI] Empty response — content may have been filtered."
            except Exception as e:
                log.error(f"[AI] legacy generate error: {e}")
                return f"[AI Error] {e}"

        # ── Demo fallback ─────────────────────────────────────────────────────
        reason = (
            "Set GEMINI_API_KEY (in .env or Settings) to get live responses."
            if not self.api_key
            else "Install the SDK:  pip install google-genai"
        )
        return (
            "⚠️  DEMO MODE — " + reason + "\n\n"
            f"Received prompt:\n{user_prompt[:400]}"
        )

    # ── Public methods ────────────────────────────────────────────────────────

    def analyse_exam_topic(self, topic: str, raw_message: str = "") -> str:
        system = (
            "You are an expert academic coach. "
            "Given an exam or test topic detected in a WhatsApp group message, "
            "produce a concise yet comprehensive study brief:\n"
            "1. Key concepts & definitions\n"
            "2. Important formulas / theorems\n"
            "3. Common exam question patterns\n"
            "4. Quick revision tips\n"
            "Format clearly with headings and bullet points."
        )
        prompt = (
            f"WhatsApp message:\n\"{raw_message}\"\n\n"
            f"Detected exam/test topic: **{topic}**\n\n"
            "Provide a focused study brief."
        )
        return self._generate(system, prompt)

    def solve_assignment(self, question: str, subject: str = "General") -> str:
        system = (
            "You are an autonomous academic tutor. "
            "Solve the problem step-by-step with formulas and derivations. "
            "Show all working clearly. Format math in LaTeX ($...$). "
            "End with a clearly labelled FINAL ANSWER."
        )
        prompt = (
            f"Subject: {subject}\n"
            f"Question: {question}\n\n"
            "Provide the complete step-by-step solution."
        )
        return self._generate(system, prompt)


# =============================================================================
# SECTION D — ASSIGNMENT SPACE MANAGER
# =============================================================================

def create_assignment_space(title: str, candidate_id: str = "user") -> Path:
    """Create a timestamped directory under SPACES_DIR for this assignment."""
    safe_title = re.sub(r"[^\w\-]", "_", title)[:40] or "assignment"
    safe_id    = re.sub(r"[^\w\-]", "_", candidate_id)[:20]
    ts         = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    folder     = SPACES_DIR / f"{safe_id}_{safe_title}_{ts}"
    folder.mkdir(parents=True, exist_ok=True)
    log.info(f"[Space] Created: {folder}")
    return folder


def save_assignment_to_space(
    folder: Path,
    topic: str,
    questions: List[Dict],
    solutions: List[Dict],
    candidate: "UserProfile",
) -> Path:
    """Write a Markdown report and JSON metadata into the assignment space."""
    now_str = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")

    # Build Markdown
    md  = f"# Assignment: {topic}\n\n"
    md += f"**Candidate:** {candidate.full_name} (`{candidate.username}`)\n"
    md += f"**Generated:** {now_str}  |  **Session:** `{candidate.session_token}`\n\n"
    md += "---\n\n"
    for i, (q, s) in enumerate(zip(questions, solutions), 1):
        md += f"## Q{i}. [{q.get('subject', 'General')}]\n\n"
        md += f"> {q.get('question', '')}\n\n"
        md += f"### Solution\n\n{s.get('solution', '')}\n\n---\n\n"

    md_path = folder / "Assignment_Report.md"
    md_path.write_text(md, encoding="utf-8")

    # Metadata JSON
    meta = {
        "topic":     topic,
        "generated": now_str,
        "candidate": candidate.to_dict(),
        "questions": questions,
        "solutions": solutions,
    }
    (folder / "metadata.json").write_text(json.dumps(meta, indent=4), encoding="utf-8")
    log.info(f"[Space] Report saved → {md_path}")
    return md_path


# =============================================================================
# SECTION E — WHATSAPP MONITOR (Selenium)
# =============================================================================

class WhatsAppMonitor:
    """
    Opens WhatsApp Web in a Chrome window (kept open in a background thread),
    navigates to ONE specified group, and pushes new message texts into a queue.
    All other chats/groups are ignored — the driver never touches them.
    """

    WA_URL          = "https://web.whatsapp.com"
    LOAD_TIMEOUT    = 90    # seconds to wait for WhatsApp Web to load / QR scan
    SEARCH_TIMEOUT  = 15
    RESULT_TIMEOUT  = 10

    # CSS selectors — more stable than XPath for WhatsApp Web
    _CSS_SIDE_PANEL   = "div#pane-side"
    _CSS_SEARCH_BOX   = 'div[contenteditable="true"][data-tab="3"]'
    _CSS_MSG_IN       = "div.message-in"
    _CSS_MSG_OUT      = "div.message-out"
    _CSS_MSG_TEXT     = "span.selectable-text"

    def __init__(
        self,
        group_name: str,
        message_queue: "queue.Queue[Dict]",
        chrome_profile_dir: str = "",
        headless: bool = False,
    ) -> None:
        self.group_name   = group_name
        self._queue       = message_queue
        self._profile_dir = chrome_profile_dir or str(SCRIPT_DIR / "chrome_profile")
        self._headless    = headless
        self._driver      = None
        self._running     = False
        self._seen:  set  = set()   # deduplication cache

    # ── Driver ────────────────────────────────────────────────────────────────

    def _build_driver(self) -> None:
        opts = ChromeOptions()
        if self._headless:
            opts.add_argument("--headless=new")
            opts.add_argument("--disable-gpu")
        opts.add_argument("--no-sandbox")
        opts.add_argument("--disable-dev-shm-usage")
        opts.add_argument("--window-size=1366,768")
        opts.add_argument("--log-level=3")
        opts.add_argument(f"--user-data-dir={self._profile_dir}")
        opts.add_experimental_option("excludeSwitches", ["enable-logging"])
        self._driver = webdriver.Chrome(options=opts)
        log.info("[WA] Chrome started.")

    # ── Navigation ────────────────────────────────────────────────────────────

    def _load_whatsapp(self) -> None:
        self._driver.get(self.WA_URL)
        log.info("[WA] Waiting for WhatsApp Web (QR scan on first run)…")
        try:
            WebDriverWait(self._driver, self.LOAD_TIMEOUT).until(
                EC.presence_of_element_located((By.CSS_SELECTOR, self._CSS_SIDE_PANEL))
            )
            log.info("[WA] WhatsApp Web ready.")
        except TimeoutException:
            log.error("[WA] Timed out waiting for WhatsApp Web main panel.")
            self._queue.put({"type": "error",
                             "text": "WhatsApp Web load timed out. Please check the browser."})

    def _open_group(self) -> bool:
        """Search for and open the target group. Returns True on success."""
        try:
            # Click the search box (try primary CSS selector first)
            search = None
            for selector in [
                self._CSS_SEARCH_BOX,
                'div[contenteditable="true"][title="Search input textbox"]',
                'div[contenteditable="true"]',
            ]:
                try:
                    search = WebDriverWait(self._driver, self.SEARCH_TIMEOUT).until(
                        EC.element_to_be_clickable((By.CSS_SELECTOR, selector))
                    )
                    break
                except TimeoutException:
                    continue

            if search is None:
                log.error("[WA] Could not find the search box.")
                return False

            search.click()
            # Clear any existing text using keyboard shortcut (works on contenteditable)
            search.send_keys(SeleniumKeys.CONTROL + "a")
            search.send_keys(SeleniumKeys.DELETE)
            time.sleep(0.3)
            search.send_keys(self.group_name)
            time.sleep(2.5)   # wait for search results to populate

            # Click on the matching group result
            group_result = WebDriverWait(self._driver, self.RESULT_TIMEOUT).until(
                EC.element_to_be_clickable(
                    (By.XPATH, f'//span[@title="{self.group_name}"]')
                )
            )
            group_result.click()
            time.sleep(2)
            log.info(f"[WA] Opened group: '{self.group_name}'")
            return True

        except (TimeoutException, NoSuchElementException, WebDriverException) as e:
            log.error(f"[WA] Failed to open group '{self.group_name}': {e}")
            self._queue.put({
                "type": "error",
                "text": f"Could not open group '{self.group_name}'. Check the name in Settings.",
            })
            return False

    # ── Message collection ────────────────────────────────────────────────────

    def _collect_new_messages(self) -> List[str]:
        new_msgs: List[str] = []
        try:
            rows = self._driver.find_elements(
                By.CSS_SELECTOR,
                f"{self._CSS_MSG_IN}, {self._CSS_MSG_OUT}",
            )
            # Only inspect the last 40 bubbles to stay fast
            for row in rows[-40:]:
                try:
                    spans = row.find_elements(By.CSS_SELECTOR, self._CSS_MSG_TEXT)
                    text  = " ".join(s.text.strip() for s in spans if s.text.strip())
                    if text and text not in self._seen:
                        self._seen.add(text)
                        new_msgs.append(text)
                        # Keep the dedup set bounded in memory
                        if len(self._seen) > 3000:
                            overage = list(self._seen)
                            self._seen = set(overage[len(overage)//2:])
                except StaleElementReferenceException:
                    continue
                except Exception:
                    continue
        except WebDriverException as e:
            log.debug(f"[WA] collect_messages warning: {e}")
        return new_msgs

    # ── Main loop (background thread) ─────────────────────────────────────────

    def run(self) -> None:
        self._running = True
        try:
            self._build_driver()
            self._load_whatsapp()
            if not self._open_group():
                return
            self._queue.put({"type": "status", "text": "monitoring"})
            while self._running:
                messages = self._collect_new_messages()
                for msg in messages:
                    log.info(f"[WA] Message: {msg[:100]}")
                    self._queue.put({"type": "message", "text": msg})
                time.sleep(2)   # 2-second poll interval
        except Exception as e:
            log.exception(f"[WA] Fatal error: {e}")
            self._queue.put({"type": "error", "text": str(e)})
        finally:
            self._quit_driver()

    def stop(self) -> None:
        self._running = False
        self._quit_driver()

    def _quit_driver(self) -> None:
        try:
            if self._driver:
                self._driver.quit()
                self._driver = None
        except Exception:
            pass


# =============================================================================
# SECTION F — MESSAGE CLASSIFIER
# =============================================================================

def classify_message(text: str):
    """
    Returns ("exam", topic_str) | ("assignment", question_str) | (None, None).
    Exam keywords take priority over assignment keywords.
    """
    lower = text.lower()

    for kw in EXAM_KEYWORDS:
        if re.search(rf"\b{re.escape(kw)}\b", lower):
            # Try to extract what comes after the keyword
            m = re.search(
                rf"\b{re.escape(kw)}\b[\s:\-–on]*([A-Za-z0-9 &/()+,]+)",
                text, re.IGNORECASE,
            )
            topic = m.group(1).strip() if m else text[:80].strip()
            return "exam", topic

    for kw in ASSIGNMENT_KEYWORDS:
        if re.search(rf"\b{re.escape(kw)}\b", lower):
            return "assignment", text

    return None, None


# =============================================================================
# SECTION G — GUI COLOUR PALETTE
# =============================================================================

DARK_BG   = "#0f172a"
CARD_BG   = "#1e293b"
BORDER    = "#334155"
ACCENT    = "#38bdf8"
TEXT_MAIN = "#f8fafc"
TEXT_MUTE = "#94a3b8"
SUCCESS   = "#10b981"
WARNING   = "#f59e0b"
DANGER    = "#ef4444"


def apply_dark_theme(root: tk.Tk) -> ttk.Style:
    """Apply the dark theme to all ttk widgets."""
    style = ttk.Style(root)
    style.theme_use("clam")
    cfg = dict(background=DARK_BG, foreground=TEXT_MAIN,
               fieldbackground=CARD_BG, troughcolor=BORDER,
               selectbackground=ACCENT, selectforeground=DARK_BG,
               font=("Segoe UI", 10))
    style.configure(".", **cfg)
    style.configure("TFrame",  background=DARK_BG)
    style.configure("TLabel",  background=DARK_BG, foreground=TEXT_MAIN)
    style.configure("TButton", background=ACCENT, foreground=DARK_BG,
                    font=("Segoe UI", 10, "bold"), padding=6)
    style.map("TButton",
              background=[("active", "#0ea5e9"), ("disabled", BORDER)],
              foreground=[("disabled", TEXT_MUTE)])
    style.configure("TNotebook",     background=DARK_BG)
    style.configure("TNotebook.Tab", background=CARD_BG, foreground=TEXT_MUTE,
                    padding=[14, 8], font=("Segoe UI", 10, "bold"))
    style.map("TNotebook.Tab",
              background=[("selected", DARK_BG)],
              foreground=[("selected", ACCENT)])
    style.configure("Treeview", background=CARD_BG, foreground=TEXT_MAIN,
                    fieldbackground=CARD_BG, rowheight=28)
    style.configure("Treeview.Heading", background=BORDER, foreground=TEXT_MUTE,
                    font=("Segoe UI", 9, "bold"))
    style.map("Treeview",
              background=[("selected", ACCENT)],
              foreground=[("selected", DARK_BG)])
    return style


# =============================================================================
# SECTION H — LOGIN WINDOW
# =============================================================================

class LoginWindow:
    """Secure login / registration dialog. Sets self.profile on success."""

    def __init__(self, auth: AuthManager) -> None:
        self.auth    = auth
        self.profile: Optional[UserProfile] = None

        self.root = tk.Tk()
        self.root.title("WhatsApp Assignment Bot — Login")
        self.root.geometry("440x570")
        self.root.configure(bg=DARK_BG)
        self.root.resizable(False, False)
        apply_dark_theme(self.root)
        self._build()
        self.root.mainloop()

    def _build(self) -> None:
        tk.Label(self.root, text="🤖  WhatsApp Assignment Bot",
                 bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 16, "bold")).pack(pady=(30, 4))
        tk.Label(self.root, text="Secure Login Portal",
                 bg=DARK_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 10)).pack(pady=(0, 18))

        frame = tk.Frame(self.root, bg=CARD_BG,
                         highlightbackground=BORDER, highlightthickness=1)
        frame.pack(fill="x", padx=40)

        nb = ttk.Notebook(frame)
        nb.pack(fill="both", expand=True, padx=14, pady=14)

        login_tab = ttk.Frame(nb)
        reg_tab   = ttk.Frame(nb)
        nb.add(login_tab, text="  Log In  ")
        nb.add(reg_tab,   text="  Register  ")

        self._build_login_tab(login_tab)
        self._build_register_tab(reg_tab)

        self._status_var = tk.StringVar(value="")
        tk.Label(self.root, textvariable=self._status_var,
                 bg=DARK_BG, fg=DANGER, font=("Segoe UI", 9),
                 wraplength=380).pack(pady=8)

    def _make_field(self, parent: tk.Widget, label: str, show: str = "") -> tk.Entry:
        tk.Label(parent, text=label, bg=CARD_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 9)).pack(anchor="w", pady=(10, 2))
        e = tk.Entry(parent, bg=CARD_BG, fg=TEXT_MAIN,
                     insertbackground=TEXT_MAIN,
                     relief="flat", show=show, font=("Segoe UI", 10),
                     highlightbackground=BORDER, highlightthickness=1)
        e.pack(fill="x", ipady=5)
        return e

    def _build_login_tab(self, tab: ttk.Frame) -> None:
        self._li_id = self._make_field(tab, "Username or Email")
        self._li_pw = self._make_field(tab, "Password", show="●")
        # Bind Enter key
        self._li_id.bind("<Return>", lambda _: self._li_pw.focus_set())
        self._li_pw.bind("<Return>", lambda _: self._do_login())
        tk.Button(
            tab, text="Log In", bg=ACCENT, fg=DARK_BG,
            font=("Segoe UI", 11, "bold"), relief="flat", cursor="hand2",
            command=self._do_login,
        ).pack(fill="x", pady=(18, 4))
        tk.Label(tab, text="Demo  →  admin / Admin@2026!",
                 bg=CARD_BG, fg=TEXT_MUTE, font=("Segoe UI", 8)).pack()

    def _build_register_tab(self, tab: ttk.Frame) -> None:
        self._reg_user  = self._make_field(tab, "Username")
        self._reg_email = self._make_field(tab, "Email Address")
        self._reg_pw    = self._make_field(tab, "Password  (≥ 8 characters)", show="●")
        self._reg_pw2   = self._make_field(tab, "Confirm Password", show="●")
        tk.Button(
            tab, text="Create Account", bg=SUCCESS, fg=DARK_BG,
            font=("Segoe UI", 11, "bold"), relief="flat", cursor="hand2",
            command=self._do_register,
        ).pack(fill="x", pady=(18, 4))

    def _show_status(self, msg: str, color: str = DANGER) -> None:
        self._status_var.set(msg)
        self.root.update_idletasks()

    def _do_login(self) -> None:
        ident = self._li_id.get().strip()
        pw    = self._li_pw.get()
        if not ident or not pw:
            self._show_status("Please enter both username/email and password.")
            return
        try:
            profile = self.auth.login(ident, pw)
        except SecurityError as e:
            self._show_status(str(e))
            return
        if profile is None:
            self._show_status("Incorrect username/email or password.")
            return
        self.profile = profile
        self.root.destroy()

    def _do_register(self) -> None:
        u  = self._reg_user.get().strip()
        e  = self._reg_email.get().strip()
        p1 = self._reg_pw.get()
        p2 = self._reg_pw2.get()
        if not u or not e or not p1:
            self._show_status("All fields are required.")
            return
        if p1 != p2:
            self._show_status("Passwords do not match.")
            return
        if self.auth.user_exists(u):
            self._show_status(f"Username '{u}' is already taken.")
            return
        if self.auth.user_exists(e):
            self._show_status(f"Email '{e}' is already registered.")
            return
        try:
            self.profile = self.auth.register(u, e, p1)
        except SecurityError as err:
            self._show_status(str(err))
            return
        self.root.destroy()


# =============================================================================
# SECTION I — MAIN APPLICATION WINDOW (3 panels)
# =============================================================================

class MainApp:
    """
    Three-tab application window:
      Tab 1 — Exam / Test Detector
      Tab 2 — Assignment Solver
      Tab 3 — File Manager
    """

    def __init__(self, user_profile: UserProfile, auth: AuthManager, no_tray: bool = False) -> None:
        self.profile   = user_profile
        self.auth      = auth
        self.settings  = load_settings()
        self.ai        = AIEngine(
            api_key=self.settings.get("gemini_api_key"),
            model=self.settings.get("gemini_model", "gemini-2.0-flash"),
        )
        self._msg_queue: "queue.Queue[Dict]" = queue.Queue()
        self._wa_monitor: Optional[WhatsAppMonitor] = None
        self._wa_thread:  Optional[threading.Thread] = None
        self._running   = True
        self._tray      = None   # pystray.Icon if tray is active

        # ── Build Tk root ─────────────────────────────────────────────────────
        self.root = tk.Tk()
        self.root.title(f"WhatsApp Assignment Bot  —  @{self.profile.username}")
        self.root.geometry("1200x760")
        self.root.minsize(900, 580)
        self.root.configure(bg=DARK_BG)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        apply_dark_theme(self.root)

        self._build_ui()
        self._refresh_files()
        if not no_tray:
            self.build_tray()
        self._poll_queue()   # start Tkinter-side queue poller (500 ms)

        # mainloop blocks until window is destroyed
        self.root.mainloop()

    # ==========================================================================
    # UI construction
    # ==========================================================================

    def _build_ui(self) -> None:
        # ── Top bar ───────────────────────────────────────────────────────────
        top = tk.Frame(self.root, bg=CARD_BG, height=50)
        top.pack(fill="x", side="top")
        top.pack_propagate(False)

        tk.Label(top, text="🤖  WhatsApp Assignment Bot",
                 bg=CARD_BG, fg=ACCENT,
                 font=("Segoe UI", 13, "bold")).pack(side="left", padx=16)

        self._status_dot = tk.Label(top, text="●  Idle",
                                    bg=CARD_BG, fg=TEXT_MUTE,
                                    font=("Segoe UI", 10))
        self._status_dot.pack(side="left", padx=12)

        tk.Label(top,
                 text=f"👤  {self.profile.username}  [{self.profile.role}]",
                 bg=CARD_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 9)).pack(side="right", padx=12)

        tk.Button(top, text="⚙  Settings", bg=CARD_BG, fg=TEXT_MUTE,
                  relief="flat", cursor="hand2",
                  command=self._open_settings).pack(side="right", padx=6)

        # Store reference to monitor button immediately
        self._btn_monitor = tk.Button(
            top, text="▶  Start Monitor",
            bg=SUCCESS, fg=DARK_BG,
            font=("Segoe UI", 10, "bold"), relief="flat", cursor="hand2",
            command=self._toggle_monitor,
        )
        self._btn_monitor.pack(side="right", padx=4)

        # ── Notebook ──────────────────────────────────────────────────────────
        self._nb = ttk.Notebook(self.root)
        self._nb.pack(fill="both", expand=True, padx=10, pady=(6, 0))

        self._build_exam_tab()
        self._build_assignment_tab()
        self._build_files_tab()
        self._build_chat_tab()

        # ── Bottom status bar ─────────────────────────────────────────────────
        bot = tk.Frame(self.root, bg=BORDER, height=22)
        bot.pack(fill="x", side="bottom")
        bot.pack_propagate(False)
        self._statusbar = tk.Label(bot, text="Ready.", bg=BORDER, fg=TEXT_MUTE,
                                   font=("Segoe UI", 8), anchor="w")
        self._statusbar.pack(side="left", padx=8)
        tk.Label(bot, text=f"Session: {self.profile.session_token}",
                 bg=BORDER, fg=TEXT_MUTE, font=("Segoe UI", 8)).pack(side="right", padx=8)

    # ==========================================================================
    # Tab 1 — Exam / Test Detector
    # ==========================================================================

    def _build_exam_tab(self) -> None:
        tab = ttk.Frame(self._nb)
        self._nb.add(tab, text="  📚  Exam / Test Detector  ")

        # Left: trigger list
        left = tk.Frame(tab, bg=DARK_BG, width=300)
        left.pack(side="left", fill="y", padx=(0, 4))
        left.pack_propagate(False)

        tk.Label(left, text="Detected Triggers", bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 11, "bold")).pack(anchor="w", padx=8, pady=(12, 4))

        self._exam_listbox = tk.Listbox(
            left, bg=CARD_BG, fg=TEXT_MAIN,
            selectbackground=ACCENT, selectforeground=DARK_BG,
            relief="flat", font=("Segoe UI", 10),
            highlightbackground=BORDER, highlightthickness=1,
        )
        self._exam_listbox.pack(fill="both", expand=True, padx=8)
        self._exam_listbox.bind("<<ListboxSelect>>", self._on_exam_select)

        btn_row = tk.Frame(left, bg=DARK_BG)
        btn_row.pack(fill="x", padx=8, pady=4)
        tk.Button(btn_row, text="🗑  Clear All", bg=CARD_BG, fg=DANGER,
                  relief="flat", cursor="hand2",
                  command=self._clear_exam_panel).pack(side="right")

        self._exam_topics: List[Dict] = []

        # Right: AI brief output
        right = tk.Frame(tab, bg=DARK_BG)
        right.pack(side="left", fill="both", expand=True)

        tk.Label(right, text="AI Study Brief", bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 11, "bold")).pack(anchor="w", padx=8, pady=(12, 4))

        self._exam_out = scrolledtext.ScrolledText(
            right, bg=CARD_BG, fg=TEXT_MAIN, insertbackground=TEXT_MAIN,
            relief="flat", font=("Consolas", 10), wrap="word",
            highlightbackground=BORDER, highlightthickness=1,
            state="disabled",
        )
        self._exam_out.pack(fill="both", expand=True, padx=8, pady=(0, 4))

        act_row = tk.Frame(right, bg=DARK_BG)
        act_row.pack(fill="x", padx=8, pady=(0, 8))
        tk.Button(act_row, text="📋  Copy", bg=CARD_BG, fg=TEXT_MUTE,
                  relief="flat", cursor="hand2",
                  command=lambda: self.root.clipboard_append(
                      self._exam_out.get("1.0", "end"))).pack(side="left")
        tk.Button(act_row, text="💾  Save Brief", bg=CARD_BG, fg=TEXT_MUTE,
                  relief="flat", cursor="hand2",
                  command=self._save_exam_brief).pack(side="left", padx=8)

    def _clear_exam_panel(self) -> None:
        self._exam_listbox.delete(0, "end")
        self._exam_topics.clear()
        self._exam_out_set("")

    def _exam_out_set(self, text: str) -> None:
        """Thread-safe helper to update the exam output box."""
        self._exam_out.configure(state="normal")
        self._exam_out.delete("1.0", "end")
        if text:
            self._exam_out.insert("end", text)
        self._exam_out.configure(state="disabled")

    def _on_exam_select(self, _event=None) -> None:
        sel = self._exam_listbox.curselection()
        if not sel:
            return
        item = self._exam_topics[sel[0]]
        self._exam_out_set(item.get("brief", ""))

    def _save_exam_brief(self) -> None:
        content = self._exam_out.get("1.0", "end").strip()
        if not content:
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".md",
            filetypes=[("Markdown", "*.md"), ("Text", "*.txt")],
            title="Save Study Brief",
            parent=self.root,
        )
        if path:
            Path(path).write_text(content, encoding="utf-8")
            self._set_status(f"Brief saved → {path}")

    # ==========================================================================
    # Tab 2 — Assignment Solver
    # ==========================================================================

    def _build_assignment_tab(self) -> None:
        tab = ttk.Frame(self._nb)
        self._nb.add(tab, text="  📝  Assignment Solver  ")

        self._questions: List[Dict] = []
        self._solutions: List[Dict] = []

        # ── Top controls ──────────────────────────────────────────────────────
        ctrl = tk.Frame(tab, bg=DARK_BG)
        ctrl.pack(fill="x", padx=8, pady=(10, 4))

        tk.Label(ctrl, text="Topic:", bg=DARK_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 10)).pack(side="left")
        self._assign_topic = tk.Entry(
            ctrl, bg=CARD_BG, fg=TEXT_MAIN, insertbackground=TEXT_MAIN,
            relief="flat", font=("Segoe UI", 10), width=26)
        self._assign_topic.pack(side="left", padx=(4, 10), ipady=4)
        self._assign_topic.insert(0, "My Assignment")

        tk.Label(ctrl, text="Subject:", bg=DARK_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 10)).pack(side="left")
        self._assign_subj = tk.Entry(
            ctrl, bg=CARD_BG, fg=TEXT_MAIN, insertbackground=TEXT_MAIN,
            relief="flat", font=("Segoe UI", 10), width=22)
        self._assign_subj.pack(side="left", padx=(4, 10), ipady=4)
        self._assign_subj.insert(0, "General STEM")

        tk.Button(ctrl, text="➕  Add Question", bg=CARD_BG, fg=ACCENT,
                  relief="flat", cursor="hand2",
                  command=lambda: self._question_dialog()).pack(side="left", padx=2)

        self._btn_solve = tk.Button(
            ctrl, text="🤖  Solve All", bg=ACCENT, fg=DARK_BG,
            font=("Segoe UI", 10, "bold"), relief="flat", cursor="hand2",
            command=self._solve_all)
        self._btn_solve.pack(side="left", padx=4)

        tk.Button(ctrl, text="🗑  Clear", bg=CARD_BG, fg=DANGER,
                  relief="flat", cursor="hand2",
                  command=self._clear_assignment).pack(side="right")

        # ── Split pane ────────────────────────────────────────────────────────
        pane = tk.PanedWindow(tab, orient="horizontal",
                              bg=DARK_BG, sashwidth=6, sashrelief="flat")
        pane.pack(fill="both", expand=True, padx=8, pady=8)

        # Left: question list
        q_frame = tk.Frame(pane, bg=DARK_BG)
        pane.add(q_frame, minsize=260)

        tk.Label(q_frame, text="Questions", bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 11, "bold")).pack(anchor="w", pady=(0, 4))

        self._q_listbox = tk.Listbox(
            q_frame, bg=CARD_BG, fg=TEXT_MAIN,
            selectbackground=ACCENT, selectforeground=DARK_BG,
            relief="flat", font=("Segoe UI", 10),
            highlightbackground=BORDER, highlightthickness=1,
        )
        self._q_listbox.pack(fill="both", expand=True)
        self._q_listbox.bind("<<ListboxSelect>>", self._on_question_select)

        btn_q = tk.Frame(q_frame, bg=DARK_BG)
        btn_q.pack(fill="x", pady=4)
        tk.Button(btn_q, text="✏  Edit", bg=CARD_BG, fg=TEXT_MUTE,
                  relief="flat", cursor="hand2",
                  command=self._edit_selected_question).pack(side="left")
        tk.Button(btn_q, text="✕  Remove", bg=CARD_BG, fg=DANGER,
                  relief="flat", cursor="hand2",
                  command=self._remove_selected_question).pack(side="left", padx=4)

        # Right: solution output
        s_frame = tk.Frame(pane, bg=DARK_BG)
        pane.add(s_frame, minsize=400)

        tk.Label(s_frame, text="Step-by-Step Solution", bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 11, "bold")).pack(anchor="w", pady=(0, 4))

        self._sol_out = scrolledtext.ScrolledText(
            s_frame, bg=CARD_BG, fg=TEXT_MAIN, insertbackground=TEXT_MAIN,
            relief="flat", font=("Consolas", 10), wrap="word",
            highlightbackground=BORDER, highlightthickness=1,
            state="disabled",
        )
        self._sol_out.pack(fill="both", expand=True)

    def _sol_set(self, text: str) -> None:
        """Thread-safe helper to update the solution output box."""
        self._sol_out.configure(state="normal")
        self._sol_out.delete("1.0", "end")
        if text:
            self._sol_out.insert("end", text)
        self._sol_out.configure(state="disabled")

    # ── Question CRUD ─────────────────────────────────────────────────────────

    def _question_dialog(self, prefill_q: str = "", prefill_s: str = "",
                          edit_idx: Optional[int] = None) -> None:
        """Add (edit_idx=None) or edit (edit_idx=int) a question."""
        is_edit = edit_idx is not None
        dlg = tk.Toplevel(self.root)
        dlg.title("Edit Question" if is_edit else "Add Question")
        dlg.geometry("580x340")
        dlg.configure(bg=DARK_BG)
        dlg.grab_set()
        dlg.transient(self.root)

        tk.Label(dlg, text="Question Text:", bg=DARK_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 10)).pack(anchor="w", padx=16, pady=(14, 2))
        txt = scrolledtext.ScrolledText(dlg, bg=CARD_BG, fg=TEXT_MAIN,
                                        insertbackground=TEXT_MAIN, height=8,
                                        font=("Segoe UI", 10), wrap="word",
                                        relief="flat")
        txt.pack(fill="both", expand=True, padx=16)
        if prefill_q:
            txt.insert("end", prefill_q)

        subj_row = tk.Frame(dlg, bg=DARK_BG)
        subj_row.pack(fill="x", padx=16, pady=(8, 0))
        tk.Label(subj_row, text="Subject:", bg=DARK_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 10)).pack(side="left")
        subj_e = tk.Entry(subj_row, bg=CARD_BG, fg=TEXT_MAIN,
                           insertbackground=TEXT_MAIN, relief="flat",
                           font=("Segoe UI", 10))
        subj_e.pack(side="left", fill="x", expand=True, padx=(6, 0), ipady=4)
        subj_e.insert(0, prefill_s or self._assign_subj.get() or "General")

        def _commit():
            q = txt.get("1.0", "end").strip()
            s = subj_e.get().strip() or "General"
            if not q:
                return
            label = f"Q{(edit_idx or len(self._questions)) + 1}: {q[:60]}{'…' if len(q)>60 else ''}"
            if is_edit:
                self._questions[edit_idx] = {"subject": s, "question": q}
                self._q_listbox.delete(edit_idx)
                self._q_listbox.insert(edit_idx, label)
                self._q_listbox.selection_set(edit_idx)
            else:
                self._questions.append({"subject": s, "question": q})
                new_idx = len(self._questions) - 1
                self._q_listbox.insert("end", label)
                self._q_listbox.selection_clear(0, "end")
                self._q_listbox.selection_set(new_idx)
                self._q_listbox.see(new_idx)
            dlg.destroy()

        tk.Button(dlg,
                  text="✔  Save" if is_edit else "✔  Add Question",
                  bg=ACCENT, fg=DARK_BG,
                  font=("Segoe UI", 10, "bold"), relief="flat", cursor="hand2",
                  command=_commit).pack(pady=10)

    def _edit_selected_question(self) -> None:
        sel = self._q_listbox.curselection()
        if not sel:
            return
        idx  = sel[0]
        item = self._questions[idx]
        self._question_dialog(prefill_q=item["question"],
                               prefill_s=item["subject"],
                               edit_idx=idx)

    def _remove_selected_question(self) -> None:
        sel = self._q_listbox.curselection()
        if not sel:
            return
        idx = sel[0]
        self._questions.pop(idx)
        if idx < len(self._solutions):
            self._solutions.pop(idx)
        # Rebuild the entire listbox to renumber cleanly
        self._q_listbox.delete(0, "end")
        for i, q in enumerate(self._questions):
            q_text = q["question"]
            label  = f"Q{i+1}: {q_text[:60]}{'…' if len(q_text)>60 else ''}"
            self._q_listbox.insert("end", label)
        # Clear solution panel since numbering has changed
        self._sol_set("")

    def _clear_assignment(self) -> None:
        self._questions.clear()
        self._solutions.clear()
        self._q_listbox.delete(0, "end")
        self._sol_set("")

    def _on_question_select(self, _event=None) -> None:
        sel = self._q_listbox.curselection()
        if not sel:
            return
        idx = sel[0]
        if idx < len(self._solutions):
            self._sol_set(self._solutions[idx].get("solution", ""))
        else:
            self._sol_set("")

    # ── Solving ───────────────────────────────────────────────────────────────

    def _solve_all(self) -> None:
        if not self._questions:
            messagebox.showinfo("No Questions",
                                "Add at least one question first.",
                                parent=self.root)
            return
        topic = self._assign_topic.get().strip() or "Assignment"
        self._sol_set("⏳  Solving — please wait…\n")
        self._btn_solve.configure(state="disabled")
        self.root.update_idletasks()
        self._solutions.clear()
        questions_snapshot = list(self._questions)   # snapshot for thread safety

        def _worker():
            folder    = create_assignment_space(topic, self.profile.candidate_id)
            solutions = []
            for i, q_item in enumerate(questions_snapshot):
                ans = self.ai.solve_assignment(q_item["question"], q_item["subject"])
                solutions.append({
                    "number":   i + 1,
                    "subject":  q_item["subject"],
                    "question": q_item["question"],
                    "solution": ans,
                })
            save_assignment_to_space(folder, topic, questions_snapshot, solutions, self.profile)
            self.root.after(0, lambda: self._on_solve_done(solutions, folder))

        threading.Thread(target=_worker, daemon=True, name="Solver").start()

    def _on_solve_done(self, solutions: List[Dict], folder: Path) -> None:
        self._solutions = solutions
        self._btn_solve.configure(state="normal")

        full_text = ""
        for s in solutions:
            full_text += f"{'─' * 60}\n"
            full_text += f"Q{s['number']}  [{s['subject']}]\n"
            full_text += f"{s['question']}\n\n"
            full_text += s["solution"]
            full_text += "\n\n"

        self._sol_out.configure(state="normal")
        self._sol_out.delete("1.0", "end")
        # Insert with coloured headings
        for s in solutions:
            self._sol_out.insert("end", "─" * 60 + "\n")
            self._sol_out.insert("end",
                                 f"Q{s['number']}  [{s['subject']}]\n", "accent")
            self._sol_out.insert("end", f"{s['question']}\n\n")
            self._sol_out.insert("end", s["solution"])
            self._sol_out.insert("end", "\n\n")
        self._sol_out.tag_configure("accent",
                                    foreground=ACCENT,
                                    font=("Consolas", 10, "bold"))
        self._sol_out.configure(state="disabled")

        self._set_status(f"✅  Solved & saved → {folder.name}")
        self._refresh_files()
        self._send_notification("Assignment Complete!",
                                f"'{folder.name}' saved with {len(solutions)} solution(s).")

    # ==========================================================================
    # Tab 3 — File Manager
    # ==========================================================================


    # ==========================================================================
    # Tab 4 — AI Chat Assistant
    # ==========================================================================

    def _build_chat_tab(self) -> None:
        tab = ttk.Frame(self._nb)
        self._nb.add(tab, text="  🤖  AI Chat  ")

        # Header
        hdr = tk.Frame(tab, bg=DARK_BG)
        hdr.pack(fill="x", padx=8, pady=(10, 4))
        tk.Label(hdr, text="AI Chat Assistant", bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 11, "bold")).pack(side="left")
        tk.Button(hdr, text="🗑  Clear Chat", bg=CARD_BG, fg=DANGER,
                  relief="flat", cursor="hand2",
                  command=self._clear_chat).pack(side="right")
        tk.Button(hdr, text="📋  Copy Last", bg=CARD_BG, fg=TEXT_MUTE,
                  relief="flat", cursor="hand2",
                  command=self._copy_last_ai_message).pack(side="right", padx=4)

        # System prompt selector
        sys_row = tk.Frame(tab, bg=DARK_BG)
        sys_row.pack(fill="x", padx=8, pady=(0, 4))
        tk.Label(sys_row, text="Mode:", bg=DARK_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 9)).pack(side="left")
        self._chat_mode_var = tk.StringVar(value="General Assistant")
        mode_cb = ttk.Combobox(sys_row, textvariable=self._chat_mode_var,
                                state="readonly", width=28,
                                values=[
                                    "General Assistant",
                                    "Academic Tutor",
                                    "Exam Coach",
                                    "Code Helper",
                                    "Essay Writer",
                                ])
        mode_cb.pack(side="left", padx=(4, 0))

        # Chat history display
        self._chat_display = scrolledtext.ScrolledText(
            tab, bg=CARD_BG, fg=TEXT_MAIN, insertbackground=TEXT_MAIN,
            relief="flat", font=("Segoe UI", 10), wrap="word",
            highlightbackground=BORDER, highlightthickness=1,
            state="disabled",
        )
        self._chat_display.pack(fill="both", expand=True, padx=8, pady=(0, 4))

        # Tag configuration for colored messages
        self._chat_display.tag_configure("user_label",
                                         foreground=ACCENT,
                                         font=("Segoe UI", 10, "bold"))
        self._chat_display.tag_configure("ai_label",
                                         foreground=SUCCESS,
                                         font=("Segoe UI", 10, "bold"))
        self._chat_display.tag_configure("user_msg",
                                         foreground=TEXT_MAIN,
                                         font=("Segoe UI", 10))
        self._chat_display.tag_configure("ai_msg",
                                         foreground="#e2e8f0",
                                         font=("Consolas", 10))
        self._chat_display.tag_configure("thinking",
                                         foreground=TEXT_MUTE,
                                         font=("Segoe UI", 9, "italic"))

        # Input area
        inp_frame = tk.Frame(tab, bg=DARK_BG)
        inp_frame.pack(fill="x", padx=8, pady=(0, 8))

        self._chat_input = scrolledtext.ScrolledText(
            inp_frame, bg=CARD_BG, fg=TEXT_MAIN, insertbackground=TEXT_MAIN,
            relief="flat", font=("Segoe UI", 10), wrap="word",
            highlightbackground=BORDER, highlightthickness=1,
            height=4,
        )
        self._chat_input.pack(side="left", fill="both", expand=True, padx=(0, 6))
        self._chat_input.bind("<Control-Return>", lambda e: self._send_chat_message())
        self._chat_input.bind("<Shift-Return>", lambda e: None)  # allow newline

        btn_col = tk.Frame(inp_frame, bg=DARK_BG)
        btn_col.pack(side="left", fill="y")

        self._btn_chat_send = tk.Button(
            btn_col, text="Send\n(Ctrl+\u21b5)", bg=ACCENT, fg=DARK_BG,
            font=("Segoe UI", 9, "bold"), relief="flat", cursor="hand2",
            width=10, command=self._send_chat_message,
        )
        self._btn_chat_send.pack(fill="x", pady=(0, 4))

        tk.Button(
            btn_col, text="Clear\nInput", bg=CARD_BG, fg=TEXT_MUTE,
            font=("Segoe UI", 9), relief="flat", cursor="hand2",
            width=10,
            command=lambda: self._chat_input.delete("1.0", "end"),
        ).pack(fill="x")

        # Internal state
        self._chat_history: List[Dict] = []   # list of {"role": "user"|"ai", "text": str}
        self._last_ai_message: str = ""

        # Welcome message
        self._append_chat_message(
            "ai",
            "👋 Hello! I'm your AI assistant powered by Gemini. "
            "Ask me anything — homework help, exam prep, coding questions, or general queries.\n"
            "Tip: Use Ctrl+Enter to send, Shift+Enter for new line.",
        )

    def _get_chat_system_prompt(self) -> str:
        mode = self._chat_mode_var.get()
        prompts = {
            "General Assistant": (
                "You are a helpful, friendly AI assistant. "
                "Answer questions clearly and concisely. "
                "If asked about academics, provide structured, educational responses."
            ),
            "Academic Tutor": (
                "You are an expert academic tutor. "
                "Explain concepts step-by-step with examples. "
                "Use analogies to make complex ideas accessible. "
                "Format math in LaTeX ($...$). "
                "Always check understanding at the end."
            ),
            "Exam Coach": (
                "You are an expert exam preparation coach. "
                "Focus on key concepts, common question patterns, and time management tips. "
                "Give concise, exam-ready summaries. "
                "Highlight what's most likely to appear in exams."
            ),
            "Code Helper": (
                "You are an expert software engineer and coding tutor. "
                "Provide clean, well-commented code examples. "
                "Explain the logic behind each solution. "
                "Suggest best practices and point out common pitfalls. "
                "Format code blocks clearly."
            ),
            "Essay Writer": (
                "You are a professional academic writer and editor. "
                "Help structure essays, improve arguments, and refine writing. "
                "Provide outlines, topic sentences, and transitions. "
                "Maintain academic tone and proper citation awareness."
            ),
        }
        return prompts.get(mode, prompts["General Assistant"])

    def _append_chat_message(self, role: str, text: str) -> None:
        """Append a message bubble to the chat display."""
        self._chat_display.configure(state="normal")
        if role == "user":
            self._chat_display.insert("end", "\nYou:  ", "user_label")
            self._chat_display.insert("end", text + "\n", "user_msg")
        else:
            self._chat_display.insert("end", "\nAI Assistant:  ", "ai_label")
            self._chat_display.insert("end", text + "\n", "ai_msg")
            self._last_ai_message = text
        self._chat_display.configure(state="disabled")
        self._chat_display.see("end")

    def _send_chat_message(self) -> None:
        """Send user message to AI and get response."""
        user_text = self._chat_input.get("1.0", "end").strip()
        if not user_text:
            return

        # Clear input
        self._chat_input.delete("1.0", "end")

        # Display user message
        self._append_chat_message("user", user_text)

        # Store in history
        self._chat_history.append({"role": "user", "text": user_text})

        # Show "thinking" indicator
        self._chat_display.configure(state="normal")
        self._chat_display.insert("end", "\nAI Assistant is thinking…\n", "thinking")
        self._chat_display.configure(state="disabled")
        self._chat_display.see("end")

        # Disable send button while processing
        self._btn_chat_send.configure(state="disabled")

        # Build conversation context (last 10 turns for context)
        history_context = ""
        recent = self._chat_history[-20:]  # last 10 exchanges
        for msg in recent[:-1]:  # exclude the message we just added
            speaker = "User" if msg["role"] == "user" else "Assistant"
            history_context += f"{speaker}: {msg['text']}\n\n"

        system_prompt = self._get_chat_system_prompt()

        def _worker():
            try:
                # Build the full prompt with conversation history
                if history_context:
                    full_prompt = (
                        f"Conversation history:\n{history_context}\n"
                        f"User: {user_text}\n\n"
                        "Please respond to the latest user message, taking the conversation history into account."
                    )
                else:
                    full_prompt = user_text

                response = self.ai._generate(system_prompt, full_prompt)
            except Exception as e:
                response = f"[Error] Could not get AI response: {e}"
            self.root.after(0, lambda: self._on_chat_response(response))

        threading.Thread(target=_worker, daemon=True, name="ChatWorker").start()

    def _on_chat_response(self, response: str) -> None:
        """Called on main thread when AI response arrives."""
        # Remove the "thinking" line
        self._chat_display.configure(state="normal")
        content = self._chat_display.get("1.0", "end")
        thinking_line = "\nAI Assistant is thinking…\n"
        if thinking_line in content:
            idx = content.rfind(thinking_line)
            # Convert character index to Tkinter text index
            line_num = content[:idx].count("\n") + 1
            # Delete from that line
            self._chat_display.delete(f"{line_num}.0", f"{line_num + 2}.0")
        self._chat_display.configure(state="disabled")

        # Append real response
        self._append_chat_message("ai", response)
        self._chat_history.append({"role": "ai", "text": response})

        # Re-enable send button
        self._btn_chat_send.configure(state="normal")
        self._chat_input.focus_set()

    def _clear_chat(self) -> None:
        """Clear the chat display and history."""
        self._chat_history.clear()
        self._last_ai_message = ""
        self._chat_display.configure(state="normal")
        self._chat_display.delete("1.0", "end")
        self._chat_display.configure(state="disabled")
        self._append_chat_message(
            "ai",
            "Chat cleared. How can I help you?",
        )

    def _copy_last_ai_message(self) -> None:
        """Copy the last AI message to clipboard."""
        if self._last_ai_message:
            self.root.clipboard_clear()
            self.root.clipboard_append(self._last_ai_message)
            self._set_status("📋  Last AI response copied to clipboard.")
        else:
            self._set_status("No AI message to copy yet.")

    def _build_files_tab(self) -> None:
        tab = ttk.Frame(self._nb)
        self._nb.add(tab, text="  📁  File Manager  ")

        # Toolbar
        bar = tk.Frame(tab, bg=DARK_BG)
        bar.pack(fill="x", padx=8, pady=(10, 4))
        tk.Label(bar, text="Assignment Spaces", bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 11, "bold")).pack(side="left")
        tk.Button(bar, text="📂  Open in Explorer", bg=CARD_BG, fg=TEXT_MUTE,
                  relief="flat", cursor="hand2",
                  command=self._open_folder_in_explorer).pack(side="right")
        tk.Button(bar, text="📄  Preview", bg=CARD_BG, fg=TEXT_MUTE,
                  relief="flat", cursor="hand2",
                  command=self._preview_selected).pack(side="right", padx=4)
        tk.Button(bar, text="🔄  Refresh", bg=CARD_BG, fg=ACCENT,
                  relief="flat", cursor="hand2",
                  command=self._refresh_files).pack(side="right", padx=4)

        # Split pane
        pane = tk.PanedWindow(tab, orient="horizontal",
                              bg=DARK_BG, sashwidth=6, sashrelief="flat")
        pane.pack(fill="both", expand=True, padx=8, pady=8)

        # Tree
        t_frame = tk.Frame(pane, bg=DARK_BG)
        pane.add(t_frame, minsize=320)

        self._tree = ttk.Treeview(
            t_frame,
            columns=("type", "size", "modified"),
            show="tree headings",
            selectmode="browse",
        )
        self._tree.heading("#0",       text="Name",     anchor="w")
        self._tree.heading("type",     text="Type",     anchor="w")
        self._tree.heading("size",     text="Size",     anchor="e")
        self._tree.heading("modified", text="Modified", anchor="w")
        self._tree.column("#0",       width=190, stretch=True)
        self._tree.column("type",     width=60,  stretch=False, anchor="w")
        self._tree.column("size",     width=70,  stretch=False, anchor="e")
        self._tree.column("modified", width=130, stretch=False, anchor="w")

        vsb = ttk.Scrollbar(t_frame, orient="vertical",   command=self._tree.yview)
        hsb = ttk.Scrollbar(t_frame, orient="horizontal", command=self._tree.xview)
        self._tree.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
        self._tree.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")
        t_frame.rowconfigure(0, weight=1)
        t_frame.columnconfigure(0, weight=1)
        self._tree.bind("<Double-1>", self._on_tree_double_click)
        self._tree.bind("<<TreeviewSelect>>", self._on_tree_select)

        # File preview
        v_frame = tk.Frame(pane, bg=DARK_BG)
        pane.add(v_frame, minsize=380)

        tk.Label(v_frame, text="File Preview", bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 11, "bold")).pack(anchor="w", pady=(0, 4))
        self._file_viewer = scrolledtext.ScrolledText(
            v_frame, bg=CARD_BG, fg=TEXT_MAIN, insertbackground=TEXT_MAIN,
            relief="flat", font=("Consolas", 9), wrap="word",
            highlightbackground=BORDER, highlightthickness=1,
            state="disabled",
        )
        self._file_viewer.pack(fill="both", expand=True)

    def _refresh_files(self) -> None:
        self._tree.delete(*self._tree.get_children())
        if not SPACES_DIR.is_dir():
            return
        for folder in sorted(SPACES_DIR.iterdir(), reverse=True):
            if not folder.is_dir():
                continue
            ts = datetime.datetime.fromtimestamp(
                folder.stat().st_mtime).strftime("%Y-%m-%d %H:%M")
            folder_id = self._tree.insert(
                "", "end",
                text=f"📁  {folder.name}",
                values=("folder", "", ts),
                tags=("folder",),
                open=False,
            )
            for f in sorted(folder.iterdir()):
                if f.is_file():
                    sz   = f.stat().st_size
                    sz_s = f"{sz / 1024:.1f} KB" if sz >= 1024 else f"{sz} B"
                    mod  = datetime.datetime.fromtimestamp(
                        f.stat().st_mtime).strftime("%Y-%m-%d %H:%M")
                    ext  = f.suffix.lstrip(".").upper() or "FILE"
                    self._tree.insert(
                        folder_id, "end",
                        text=f"📄  {f.name}",
                        values=(ext, sz_s, mod),
                        tags=("file", str(f)),
                    )
        self._tree.tag_configure("folder", foreground=ACCENT)
        self._tree.tag_configure("file",   foreground=TEXT_MAIN)

    def _selected_file_path(self) -> Optional[Path]:
        iid  = self._tree.focus()
        tags = self._tree.item(iid, "tags")
        if "file" in tags:
            # Last tag is the path string
            path_str = [t for t in tags if t not in ("file",)]
            if path_str:
                return Path(path_str[-1])
        return None

    def _selected_folder_path(self) -> Optional[Path]:
        iid = self._tree.focus()
        # Walk up to the top-level folder item
        parent = self._tree.parent(iid)
        top_id = parent if parent else iid
        name   = self._tree.item(top_id, "text").replace("📁  ", "").strip()
        path   = SPACES_DIR / name
        return path if path.is_dir() else None

    def _on_tree_select(self, _event=None) -> None:
        fp = self._selected_file_path()
        if fp:
            self._preview_file(fp)

    def _on_tree_double_click(self, _event=None) -> None:
        fp = self._selected_file_path()
        if fp:
            self._preview_file(fp)
        else:
            # Toggle folder expand
            iid = self._tree.focus()
            if self._tree.item(iid, "open"):
                self._tree.item(iid, open=False)
            else:
                self._tree.item(iid, open=True)

    def _preview_selected(self) -> None:
        fp = self._selected_file_path()
        if fp:
            self._preview_file(fp)
        else:
            messagebox.showinfo("Select a File",
                                "Please select a file in the tree first.",
                                parent=self.root)

    def _preview_file(self, path: Path) -> None:
        self._file_viewer.configure(state="normal")
        self._file_viewer.delete("1.0", "end")
        try:
            content = path.read_text(encoding="utf-8", errors="replace")
            self._file_viewer.insert("end", content)
        except Exception as e:
            self._file_viewer.insert("end", f"Cannot read file:\n{e}")
        self._file_viewer.configure(state="disabled")

    def _open_folder_in_explorer(self) -> None:
        path = self._selected_folder_path()
        if path is None:
            messagebox.showinfo("No Folder Selected",
                                "Select a folder or file first.",
                                parent=self.root)
            return
        try:
            if sys.platform == "win32":
                os.startfile(str(path))
            elif sys.platform == "darwin":
                subprocess.Popen(["open", str(path)])
            else:
                subprocess.Popen(["xdg-open", str(path)])
        except Exception as e:
            messagebox.showerror("Error", str(e), parent=self.root)

    # ==========================================================================
    # Settings Dialog
    # ==========================================================================

    def _open_settings(self) -> None:
        dlg = tk.Toplevel(self.root)
        dlg.title("⚙  Settings")
        dlg.geometry("580x600")
        dlg.configure(bg=DARK_BG)
        dlg.grab_set()
        dlg.transient(self.root)
        dlg.columnconfigure(1, weight=1)

        tk.Label(dlg, text="⚙  Bot Settings", bg=DARK_BG, fg=ACCENT,
                 font=("Segoe UI", 13, "bold")).grid(
            row=0, column=0, columnspan=2, padx=16, pady=(16, 10), sticky="w")

        def _lbl(text: str, row: int) -> None:
            tk.Label(dlg, text=text, bg=DARK_BG, fg=TEXT_MUTE,
                     font=("Segoe UI", 10)).grid(
                row=row, column=0, sticky="w", padx=16, pady=(10, 2))

        def _entry(row: int, show: str = "") -> tk.Entry:
            e = tk.Entry(dlg, bg=CARD_BG, fg=TEXT_MAIN,
                         insertbackground=TEXT_MAIN,
                         relief="flat", font=("Segoe UI", 10), show=show,
                         highlightbackground=BORDER, highlightthickness=1)
            e.grid(row=row, column=1, sticky="ew", padx=16, ipady=4)
            return e

        _lbl("WhatsApp Group Name:", 1)
        e_group = _entry(1)
        e_group.insert(0, self.settings.get("group_name", ""))

        _lbl("Gemini API Key:", 2)
        e_api = _entry(2, show="●")
        e_api.insert(0, self.settings.get("gemini_api_key", ""))
        tk.Button(dlg, text="👁", bg=CARD_BG, fg=TEXT_MUTE,
                  relief="flat", cursor="hand2",
                  command=lambda: e_api.configure(
                      show="" if e_api.cget("show") else "●")).grid(
            row=2, column=2, padx=(0, 8))

        _lbl("Gemini Model:", 3)
        model_var = tk.StringVar(value=self.settings.get("gemini_model", "gemini-2.0-flash"))
        ttk.Combobox(dlg, textvariable=model_var, state="readonly",
                     values=["gemini-2.0-flash", "gemini-1.5-flash",
                             "gemini-1.5-pro", "gemini-2.0-pro"]).grid(
            row=3, column=1, sticky="ew", padx=16, pady=(10, 2))

        _lbl("Poll Interval (seconds):", 4)
        e_poll = _entry(4)
        e_poll.insert(0, str(self.settings.get("poll_interval", 5)))

        _lbl("Chrome Profile Dir:", 5)
        e_chrome = _entry(5)
        e_chrome.insert(0, self.settings.get("chrome_profile_dir", ""))

        _lbl("Headless Browser:", 6)
        headless_var = tk.BooleanVar(value=self.settings.get("headless_browser", False))
        tk.Checkbutton(dlg, text="Hide browser window (enable after first QR scan)",
                       variable=headless_var,
                       bg=DARK_BG, fg=TEXT_MAIN,
                       selectcolor=CARD_BG, activebackground=DARK_BG).grid(
            row=6, column=1, sticky="w", padx=16)

        # ── Change Password ──────────────────────────────────────────────────
        tk.Frame(dlg, bg=BORDER, height=1).grid(
            row=7, column=0, columnspan=3, sticky="ew", padx=16, pady=(18, 4))
        tk.Label(dlg, text="Change Password", bg=DARK_BG, fg=TEXT_MUTE,
                 font=("Segoe UI", 10, "bold")).grid(
            row=8, column=0, columnspan=2, sticky="w", padx=16, pady=(4, 0))

        _lbl("Current Password:", 9)
        e_old = _entry(9, show="●")
        _lbl("New Password:", 10)
        e_new = _entry(10, show="●")
        _lbl("Confirm New:", 11)
        e_new2 = _entry(11, show="●")

        st_lbl = tk.Label(dlg, text="", bg=DARK_BG, fg=DANGER,
                          font=("Segoe UI", 9))
        st_lbl.grid(row=12, column=0, columnspan=2, padx=16, pady=4)

        def _save() -> None:
            # Validate & save settings
            self.settings["group_name"]         = e_group.get().strip()
            self.settings["gemini_api_key"]     = e_api.get().strip()
            self.settings["gemini_model"]       = model_var.get()
            self.settings["chrome_profile_dir"] = e_chrome.get().strip()
            self.settings["headless_browser"]   = headless_var.get()
            try:
                self.settings["poll_interval"] = max(1, int(e_poll.get().strip()))
            except ValueError:
                pass

            # Optional password change
            old_pw  = e_old.get()
            new_pw  = e_new.get()
            new_pw2 = e_new2.get()
            if old_pw or new_pw or new_pw2:
                if new_pw != new_pw2:
                    st_lbl.config(text="New passwords do not match.")
                    return
                try:
                    ok = self.auth.change_password(self.profile.username, old_pw, new_pw)
                    if not ok:
                        st_lbl.config(text="Current password is incorrect.")
                        return
                except SecurityError as err:
                    st_lbl.config(text=str(err))
                    return

            save_settings(self.settings)
            # Reinitialise AI engine with updated key/model
            self.ai = AIEngine(
                api_key=self.settings.get("gemini_api_key"),
                model=self.settings.get("gemini_model", "gemini-2.0-flash"),
            )
            self._set_status("✅  Settings saved.")
            dlg.destroy()

        tk.Button(dlg, text="💾  Save Settings", bg=ACCENT, fg=DARK_BG,
                  font=("Segoe UI", 11, "bold"), relief="flat", cursor="hand2",
                  command=_save).grid(row=13, column=0, columnspan=3,
                                       padx=16, pady=14, sticky="ew")

    # ==========================================================================
    # WhatsApp Monitor Control
    # ==========================================================================

    def _toggle_monitor(self) -> None:
        if self._wa_thread and self._wa_thread.is_alive():
            self._stop_monitor()
        else:
            self._start_monitor()

    def _start_monitor(self) -> None:
        if not SELENIUM_OK:
            messagebox.showerror(
                "Selenium Not Installed",
                "Install selenium:\n\n  pip install selenium\n\n"
                "Also ensure 'chromedriver' is on your PATH or install:\n"
                "  pip install webdriver-manager",
                parent=self.root,
            )
            return
        group = self.settings.get("group_name", "").strip()
        if not group:
            messagebox.showerror(
                "No Group Configured",
                "Please set the WhatsApp Group Name in ⚙ Settings first.",
                parent=self.root,
            )
            return
        log.info(f"[Monitor] Starting for group: '{group}'")
        self._wa_monitor = WhatsAppMonitor(
            group_name=group,
            message_queue=self._msg_queue,
            chrome_profile_dir=self.settings.get("chrome_profile_dir", ""),
            headless=self.settings.get("headless_browser", False),
        )
        self._wa_thread = threading.Thread(
            target=self._wa_monitor.run,
            daemon=True,
            name="WAMonitor",
        )
        self._wa_thread.start()
        self._btn_monitor.configure(text="■  Stop Monitor", bg=DANGER, fg="#fff")
        self._status_dot.configure(text="●  Connecting…", fg=WARNING)
        self._set_status(f"⏳  Connecting to group: '{group}'…")

    def _stop_monitor(self) -> None:
        if self._wa_monitor:
            threading.Thread(target=self._wa_monitor.stop,
                             daemon=True, name="WAStop").start()
            self._wa_monitor = None
        self._btn_monitor.configure(text="▶  Start Monitor", bg=SUCCESS, fg=DARK_BG)
        self._status_dot.configure(text="●  Idle", fg=TEXT_MUTE)
        self._set_status("■  Monitor stopped.")

    # ==========================================================================
    # Queue Poller — runs every 500 ms in Tkinter main thread
    # ==========================================================================

    def _poll_queue(self) -> None:
        try:
            while True:
                item = self._msg_queue.get_nowait()
                self._handle_queue_item(item)
        except queue.Empty:
            pass
        if self._running:
            self.root.after(500, self._poll_queue)

    def _handle_queue_item(self, item: Dict) -> None:
        kind = item.get("type", "")
        text = item.get("text", "")

        if kind == "status" and text == "monitoring":
            self._status_dot.configure(text="●  Monitoring", fg=SUCCESS)
            self._set_status(f"▶  Live — monitoring '{self.settings.get('group_name', '')}'")
            return

        if kind == "error":
            self._status_dot.configure(text="●  Error", fg=DANGER)
            self._set_status(f"⚠  WA Error: {text}")
            messagebox.showerror("WhatsApp Error", text, parent=self.root)
            self._btn_monitor.configure(text="▶  Start Monitor", bg=SUCCESS, fg=DARK_BG)
            return

        if kind != "message":
            return

        category, payload = classify_message(text)
        if category == "exam":
            self._dispatch_exam(payload, raw=text)
        elif category == "assignment":
            self._dispatch_assignment(payload)

    # ── Dispatchers ───────────────────────────────────────────────────────────

    def _dispatch_exam(self, topic: str, raw: str = "") -> None:
        self._set_status(f"📚  Exam keyword detected → analysing '{topic}'…")
        self._nb.select(0)
        self._exam_out_set(f"⏳  Generating study brief for: {topic}\n\nPlease wait…")

        def _worker():
            brief = self.ai.analyse_exam_topic(topic, raw)
            self.root.after(0, lambda: self._add_exam_result(topic, brief))

        threading.Thread(target=_worker, daemon=True, name="ExamWorker").start()

    def _add_exam_result(self, topic: str, brief: str) -> None:
        ts    = datetime.datetime.now().strftime("%H:%M:%S")
        entry = {"topic": topic, "brief": brief, "time": ts}
        self._exam_topics.append(entry)
        self._exam_listbox.insert("end", f"[{ts}]  {topic}")
        self._exam_listbox.selection_clear(0, "end")
        self._exam_listbox.selection_set("end")
        self._exam_listbox.see("end")
        self._exam_out_set(brief)
        self._set_status(f"✅  Study brief ready for: {topic}")
        self._send_notification("Exam Detected!", f"Study brief ready for: {topic}")

    def _dispatch_assignment(self, raw_text: str) -> None:
        self._set_status("📝  Assignment keyword detected — opening solver…")
        self._nb.select(1)
        self.root.after(50, lambda: self._question_dialog(prefill_q=raw_text))

    # ==========================================================================
    # System Tray
    # ==========================================================================

    def build_tray(self) -> None:
        """Call this BEFORE mainloop starts (called from main())."""
        if not TRAY_OK:
            return
        # Build a simple icon
        img  = PilImage.new("RGBA", (64, 64), color=(31, 41, 55, 255))
        draw = PilDraw.Draw(img)
        draw.ellipse([6, 6, 58, 58], fill=(56, 189, 248, 255))
        draw.rectangle([22, 22, 42, 42], fill=(15, 23, 42, 255))

        menu = pystray.Menu(
            pystray.MenuItem("Show",  lambda icon, item: self.root.after(0, self.root.deiconify)),
            pystray.MenuItem("Hide",  lambda icon, item: self.root.after(0, self.root.withdraw)),
            pystray.MenuItem("Quit",  lambda icon, item: self.root.after(0, self._on_close)),
        )
        self._tray = pystray.Icon("WABot", img, "WA Assignment Bot", menu)
        # Run tray in its own daemon thread so it doesn't block mainloop
        threading.Thread(target=self._tray.run, daemon=True, name="Tray").start()
        log.info("[Tray] System tray icon started.")

    # ==========================================================================
    # Utilities
    # ==========================================================================

    def _set_status(self, msg: str) -> None:
        self._statusbar.configure(text=msg)

    def _send_notification(self, title: str, message: str) -> None:
        if PLYER_OK:
            try:
                _plyer_notification.notify(
                    title=title, message=message,
                    app_name="WA Assignment Bot", timeout=8,
                )
                return
            except Exception:
                pass
        if sys.platform == "win32":
            try:
                safe_t = title.replace("'", "''")
                safe_m = message.replace("'", "''")
                ps = (
                    "[reflection.assembly]::loadwithpartialname('System.Windows.Forms') | Out-Null; "
                    "[reflection.assembly]::loadwithpartialname('System.Drawing') | Out-Null; "
                    "$n = New-Object System.Windows.Forms.NotifyIcon; "
                    "$n.Icon = [System.Drawing.SystemIcons]::Information; "
                    f"$n.BalloonTipTitle = '{safe_t}'; "
                    f"$n.BalloonTipText  = '{safe_m}'; "
                    "$n.Visible = $True; $n.ShowBalloonTip(5000); "
                    "Start-Sleep -Seconds 2; $n.Dispose()"
                )
                subprocess.Popen(
                    ["powershell", "-NoProfile", "-NonInteractive", "-Command", ps],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                )
            except Exception:
                pass

    # ==========================================================================
    # Window close
    # ==========================================================================

    def _on_close(self) -> None:
        if messagebox.askyesno("Quit", "Stop the bot and exit?", parent=self.root):
            self._running = False
            self._stop_monitor()
            # Safely stop tray if it was started
            if self._tray is not None:
                try:
                    self._tray.stop()
                except Exception:
                    pass
            self.root.destroy()


# =============================================================================
# ENTRY POINT
# =============================================================================

def main() -> None:
    auth = AuthManager()
    args = sys.argv[1:]

    if "--help" in args or "-h" in args:
        print(
            "Usage: python test.py [OPTIONS]\n"
            "  --list-users   Print all registered accounts\n"
            "  --no-tray      Disable system tray icon\n"
            "  --help         Show this help\n"
        )
        sys.exit(0)

    if "--list-users" in args:
        for u in auth.list_users():
            print(f"  @{u['username']}  <{u['email']}>  [{u['role']}]")
        sys.exit(0)

    # Show login dialog (blocks until success or cancel)
    login_win = LoginWindow(auth)
    if login_win.profile is None:
        log.info("[Boot] Login cancelled — exiting.")
        sys.exit(0)

    user_profile = login_win.profile
    log.info(
        f"[Boot] Authenticated: @{user_profile.username} "
        f"[{user_profile.role}]  token={user_profile.session_token}"
    )

    # Create main app (tray and mainloop are managed inside __init__)
    MainApp(user_profile, auth, no_tray="--no-tray" in args)


if __name__ == "__main__":
    main()
