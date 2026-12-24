#!/usr/bin/env python3
"""Rádio Beat hub: the shared database every Rádio Beat reaches over the internet.

It keeps what the apps send it (the enhanced pictures with their notes, the songs played, the track info looked
up) and hands it to every other app. Each thing it takes gets the next number (seq), so an app asks for "what
came after n" and never misses something another app sent late. Standard library only; one folder of data:

    files/<sha1>.jpg|.txt   pictures and their notes (never replaced once there)
    hub.db                  SQLite: files, plays, songinfo (each row with its seq)

Anyone can send, so everything is checked: names (40 hex + .jpg/.txt), whole JPEGs, sizes, text lengths, cover
links only from the music services' picture servers, a total size cap, and a per-address rate limit.

    radio_beat_hub.py [--port 48766] [--data ~/.local/share/radio-beat-hub] [--max-gb 20]
"""

import argparse
import http.server
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import threading
import time
from collections import defaultdict, deque

NAME = re.compile(r"^[0-9a-f]{40}\.(jpg|txt)$")
FILE_MAX = 40 << 20  # a picture's bytes at most
BODY_MAX = 4 << 20  # a list of plays or song info at most
PAGE = 2000  # rows per answer
SAME = 1800  # s: the same song this close in time is the same play (as the app's History.SAME)
COVER_HOSTS = re.compile(r"^https://([a-z0-9-]+\.)*(dzcdn\.net|mzstatic\.com|ytimg\.com|deezer\.com|"
                         r"apple\.com|googleusercontent\.com|radiobeat\.cz|coverartarchive\.org|aukro\.cz|hvezda\.cz)/", re.I)
LOG_MAX = 256 << 10  # bytes of a computer's log kept (its newest part); never served back over the internet
SHOT_MAX = 12 << 20  # bytes of a window's picture at most
LOGS_MAX = 40  # computers' logs at most (the oldest dropped)
LOG_ID = re.compile(r"^(?!\.)[A-Za-z0-9._-]{1,80}$")  # (no leading dot: never .. or a hidden file)
ALIVE_FOR = 150  # s: a computer that said "on" (or asked for a picture) this recently is on
FASTER = 1.05  # a higher score by this much: then the work is that computer's (scores stay as measured: no
# going back and forth between two)
TAKEOVER = 20  # s: a faster computer takes over what a slower one began only this soon after it began; later the
# slower one finishes it (the user: let it finish, the fastest gets the next one)
DEFER = 40  # s: a picture on the screen waits this long for a faster computer playing to ask for it, then anyone's
CLAIM_TTL = 240  # s: a picture being made is that computer's this long (it may have gone: then anyone's again)
CLAIMS_MAX = 5000
TR_HOURS = (8, 17)  # Claude translates right away only 8:00-17:00 (the user); the rest: the morning batch
TR_BATCH, TR_DAY = 20, 400  # names per translation request, names Claude translates a day at most (all apps)
TR_MODEL = "haiku"  # plain English -> Czech names: the small model does it as well, for a fraction of the usage
TR_PROMPT = """You translate the names of songs, albums, bands and performers for a Czech radio app. The app shows them as
"Original (Czech)", for example "Boys Don't Cry (Kluci nepláčou)", "Wheel in the Sky (Kolo na nebi)",
"Thundermother (Matka hromu)", "Mean Streak (Zlá vlna)". The owner wants EVERYTHING that means something in
English translated, also when it looks like a name, and enjoys playful literal translations.

For every name in the JSON list below give its natural Czech translation, the way a Czech fan would say it.
- Song, album and band names: always translate the meaning, even short or odd ones (Kiss → Polibek,
  Queen → Královna, Aerosmith → Letecký kovář, Godsmack → Boží facka).
- A performer's one-word stage name that is an English word gets "Pan" (or "Paní" for a woman):
  Sting → Pan Žihadlo, Meat Loaf → Pan Sekaná, Slash → Pan Sek, Seal → Pan Tuleň.
- A person's longer name: translate every part that is an English word, first names too, keep the rest:
  Billy Idol → Obušek Modla, Alice Cooper → Alenka Bednářová, Chuck Berry → Hoď Bobule, Cat Stevens → Kocour
  Stevens, Bruce Springsteen → Bruce Pramenokámen. A first name kept as a name goes into its Czech form when it
  has one, so it sounds Czech: Tom Petty → Tomáš Malicherný, Tom Waits → Tomáš Čeká, John Lennon → Jan
  Lennon, Joe Cocker → Pepa Kokršpaněl. But a first name that is itself an English word is translated as the
  word first: Billy → Obušek, Jimmy → Páčidlo (Jimmy Page → Páčidlo Stránka), Bob → Splávek, Roger → Rozumím,
  Don → Obleč, Harry → Sužuj, Buddy → Kámoš.
- A performer or band inside a longer name (best of, greatest hits, tribute, "feat.") is translated by the same rules
  and put in the right case: The Very Best Of Sting And The Police → To nejlepší od pana Žihadla a Policie,
  The Best Of Joe Cocker → To nejlepší od Pepy Kokršpaněla, Greatest Hits: The Mamas → Největší hity: Mámy.
- Leave out additions like years, "(Live)", "(Remastered)", "- Single", "(Deluxe Edition)" in the Czech.
- A name in another foreign language (German, French, Spanish...) is translated the same way (Lettres d'amour →
  Milostné dopisy); a place or a first name on its own gets its Czech form when that differs (Holland → Holandsko,
  Alaska → Aljaška, Genevieve → Jenovéfa).
Give an empty string "" ONLY when nothing in it means anything in any foreign language: a plain personal name with no
word in it (Joe Lynn Turner), names already Czech or Slovak (also without accents, like "BALADA O SPINAVEJCH
FUSEKLICH"), places called the same in Czech, and made-up words.

Reply with ONLY one JSON object mapping each name exactly as given to its Czech, nothing else.

"""
# The Rádio Beat server (2026-12-21, tools/rb_server.py on the Volta PC, Radeon VII): when it's on, it makes every
# picture (the apps send it the original and wait for the result, made here otherwise) and translates every name
# (the hub hands them over and waits a while for the Czech). It proves itself with the token in <data>/server-token.
SERVER_KINDS = re.compile(r"^(cover|track|logo|show|bg|pic:.*)$")  # (not the app's own icon)
JOBS_MAX = 300  # pictures waiting for the server at most
JOB_MAX = 20 << 20  # an original's bytes at most
TR_WAIT = 90  # s an app's translate request waits for the server's Czech (the rest comes with the titles round)
RATE = (3000, 600)  # requests per address in this many seconds at most (a first upload sends ~1000 pictures)



def _credit_ok(c):
    """Who made something (the apps' credits): short strings of known keys only."""
    if not isinstance(c, dict):
        return None
    c = {k: v.strip()[:80] for k, v in c.items() if k in ("pc", "cpu", "ram", "gpu", "sw", "svc", "s", "wh") and isinstance(v, str)
         and v.strip()}
    return c or None


def _credit_load(text):
    try:
        return _credit_ok(json.loads(text)) if text else None
    except ValueError:
        return None


# the names Claude translates here: on Anthropic's computers, asked by this one (the hub's, the Ren7000)
CLAUDE_CREDIT = {"svc": "Claude (Anthropic)", "pc": {"ryzen7030pro": "Ren7000"}.get(os.uname().nodename.split(".")[0],
                                                                                    os.uname().nodename.split(".")[0])}

class Hub:
    def __init__(self, data: str, max_bytes: int):
        self.dir = os.path.join(data, "files")
        os.makedirs(self.dir, exist_ok=True)
        self.max_bytes = max_bytes
        self.lock = threading.Lock()
        self.claims: dict[str, tuple] = {}  # picture being made -> (who, until, its speed); in memory, short-lived
        self.alive: dict[str, dict] = {}  # computer -> {speed, playing, able, free, at}: who's on and how fast
        self.deferred: dict[str, float] = {}  # picture left to a faster computer -> until when it waits for it
        self.claims_lock = threading.Lock()
        self.jobs: dict[str, tuple] = {}  # picture -> (meta, original bytes, when): waiting for the server
        self.jobs_cv = threading.Condition(self.claims_lock)
        self.tr_queue: dict[str, str] = {}  # title_key -> name: waiting for the server's translation
        self.tr_cv = threading.Condition()
        self.server_at = -1e9  # when the server last asked for work
        self.failed: set = set()  # pictures the server couldn't make: the apps make them
        self.server_tr_at = -1e9  # when its translator last asked
        tok = os.path.join(data, "server-token")
        if not os.path.exists(tok):
            with open(tok, "w") as f:
                f.write(os.urandom(24).hex())
            os.chmod(tok, 0o600)
        with open(tok) as f:
            self.token = f.read().strip()
        self.db = sqlite3.connect(os.path.join(data, "hub.db"), check_same_thread=False)
        self.db.executescript("""
            PRAGMA journal_mode = WAL;
            CREATE TABLE IF NOT EXISTS files (seq INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT UNIQUE, size INTEGER,
                                              at REAL);
            CREATE TABLE IF NOT EXISTS plays (seq INTEGER PRIMARY KEY AUTOINCREMENT, at REAL, artist TEXT,
                                              title TEXT, album TEXT, show TEXT, host TEXT, cover TEXT, facts TEXT);
            CREATE INDEX IF NOT EXISTS plays_song ON plays (lower(artist), lower(title), at);
            CREATE TABLE IF NOT EXISTS songinfo (seq INTEGER UNIQUE, artist TEXT, title TEXT, album TEXT,
                                                 cover TEXT, facts TEXT, shown_artist TEXT, shown_title TEXT,
                                                 PRIMARY KEY (artist, title));
            CREATE TABLE IF NOT EXISTS counter (name TEXT PRIMARY KEY, n INTEGER);
            CREATE TABLE IF NOT EXISTS titles (seq INTEGER UNIQUE, name TEXT PRIMARY KEY, cs TEXT);
            CREATE TABLE IF NOT EXISTS namesakes (seq INTEGER UNIQUE, name TEXT PRIMARY KEY, v INTEGER,
                                                  tmdb INTEGER, people TEXT);
            CREATE TABLE IF NOT EXISTS tr_none (name TEXT PRIMARY KEY, at REAL);
            CREATE TABLE IF NOT EXISTS computers (name TEXT PRIMARY KEY, score REAL, cpu TEXT, gpu TEXT, seen REAL);
        """)
        self.db.execute("UPDATE songinfo SET cover = NULL WHERE cover LIKE '%/hqdefault.jpg'")  # (small stills, before 24 Dec 2026)
        self.db.commit()
        try:  # 22 Dec 2026: who translated a name (the credits: the server's model, Claude, an app's DeepL)
            self.db.execute("ALTER TABLE titles ADD COLUMN by TEXT")
        except sqlite3.OperationalError:
            pass
        try:  # 21 Dec 2026: the computers' memory (GB) for the chart (CPU + GPU + RAM, no names)
            self.db.execute("ALTER TABLE computers ADD COLUMN ram INTEGER")
        except sqlite3.OperationalError:
            pass
        try:  # and which version of the score test measured it (0.49.74)
            self.db.execute("ALTER TABLE computers ADD COLUMN test INTEGER")
        except sqlite3.OperationalError:
            pass
        try:  # and the system it runs (0.49.71)
            self.db.execute("ALTER TABLE computers ADD COLUMN os TEXT")
        except sqlite3.OperationalError:
            pass
        self.tr_lock = threading.Lock()  # one Claude at a time
        self.tr_day = (time.strftime("%Y-%m-%d"), 0)
        self.used = self.db.execute("SELECT COALESCE(SUM(size), 0) FROM files").fetchone()[0]

    # --- pictures ---------------------------------------------------------------------------------------------
    def list_files(self, since: int) -> dict:
        with self.lock:
            rows = self.db.execute("SELECT seq, name FROM files WHERE seq > ? ORDER BY seq LIMIT ?",
                                   (since, PAGE * 5)).fetchall()
        return {"id": "hub", "files": [n for _, n in rows], "next": rows[-1][0] if rows else since,
                "more": len(rows) == PAGE * 5}

    def put_log(self, who: str, text: bytes) -> int:
        """A computer's log (its newest part), for whoever runs the hub to read (logs/<who>.log): the app's own
        trouble on computers nobody here can look at. 204 kept, 400 not text."""
        try:
            text.decode()
        except UnicodeDecodeError:
            return 400
        folder = os.path.join(os.path.dirname(self.dir), "logs")
        os.makedirs(folder, exist_ok=True)
        path = os.path.join(folder, who + ".log")
        with open(path + ".part", "wb") as f:
            f.write(text[-LOG_MAX:])
        os.replace(path + ".part", path)
        logs = sorted((os.path.join(folder, f) for f in os.listdir(folder) if f.endswith(".log")), key=os.path.getmtime)
        for old in logs[:-LOGS_MAX]:
            os.remove(old)
        return 204

    def put_shot(self, who: str, data: bytes) -> int:
        """A picture of a computer's Rádio Beat window (its own window only), beside its log: logs/<who>.jpg."""
        if data[:3] == b"\xff\xd8\xff" and data[-2:] == b"\xff\xd9":
            ext = ".jpg"
        elif data[:8] == b"\x89PNG\r\n\x1a\n":
            ext = ".png"  # (where the JPEG encoder isn't at hand: Bazzite's sandboxed image loaders)
        else:
            return 400
        folder = os.path.join(os.path.dirname(self.dir), "logs")
        os.makedirs(folder, exist_ok=True)
        for old in (".jpg", ".png"):
            if old != ext and os.path.exists(os.path.join(folder, who + old)):
                os.remove(os.path.join(folder, who + old))
        path = os.path.join(folder, who + ext)
        with open(path + ".part", "wb") as f:
            f.write(data)
        os.replace(path + ".part", path)
        return 204

    def _seen(self, by: str, info: dict, now: float) -> dict:
        a = self.alive.setdefault(by, {"speed": 0.0, "playing": False, "able": False, "free": False})
        before = (a["speed"], a.get("cpu"), a.get("gpu"), a.get("ram"), a.get("os"))
        if "test" not in info and "ram" in info:  # (0.49.70-73 send ram but not test: test v3)
            info = {**info, "test": 3}
        for k in ("speed", "playing", "able", "free", "cpu", "gpu", "ram", "os", "test"):
            if k in info:  # ram: "64 GB DDR4 3200" (0.49.71) or GB (0.49.70)
                a[k] = (float(info[k]) if k == "speed" else int(info[k] or 0) if k == "test"
                        else str(info[k])[:120] if k in ("cpu", "gpu", "ram", "os")
                        else bool(info[k]))
        if before != (a["speed"], a.get("cpu"), a.get("gpu"), a.get("ram"), a.get("os")) or now - a.get("saved", -1e9) > 600:
            a["saved"] = now  # the chart of computers (kept: who's been on, how fast)
            try:
                with self.lock, self.db:
                    # (a computer not measured yet with this test sends 0: its older score stays, with its test)
                    self.db.execute("INSERT INTO computers (name, score, cpu, gpu, seen, ram, os, test) VALUES (?, ?, ?, ?, ?, ?, ?, ?) "
                                    "ON CONFLICT(name) DO UPDATE SET test=CASE WHEN excluded.score > 0 THEN "
                                    "COALESCE(excluded.test, test) ELSE test END, "
                                    "score=CASE WHEN excluded.score > 0 THEN excluded.score ELSE score END, cpu=COALESCE(excluded.cpu, "
                                    "cpu), gpu=COALESCE(excluded.gpu, gpu), seen=excluded.seen, ram=COALESCE(excluded.ram, ram), "
                                    "os=COALESCE(excluded.os, os)",
                                    (by, a["speed"], a.get("cpu"), a.get("gpu"), time.time(), a.get("ram"), a.get("os"),
                                     a.get("test")))
            except Exception as e:
                print(f"hub: computers: {e}", file=sys.stderr)
        a["at"] = now
        if len(self.alive) > 200:
            self.alive = {k: v for k, v in self.alive.items() if now - v["at"] < ALIVE_FOR}
        return a

    def _faster(self, by: str, kind: str, now: float) -> str:
        """The fastest computer on that's FASTER times faster than `by` and can take this kind of picture now:
        one playing for the picture on the screen, one with nothing else to do for an old one; "": none."""
        mine = self.alive.get(by, {}).get("speed", 0.0)
        best, top = "", 0.0
        for who, a in self.alive.items():
            if who == by or now - a.get("at", 0) > ALIVE_FOR or not a.get("able"):
                continue
            if a["speed"] > max(mine * FASTER, top) and (a.get("free") if kind == "bg" else a.get("playing")):
                best, top = who, a["speed"]
        return best

    def computers(self) -> list:
        """The chart: every computer that's been on, highest score first, and whether it's on now."""
        now = time.monotonic()
        with self.lock:
            rows = self.db.execute("SELECT name, score, cpu, gpu, seen, ram, os, test FROM computers ORDER BY score DESC").fetchall()
        return [{"name": n, "score": sc, "cpu": c, "gpu": g, "ram": r, "os": o, "test": v, "seen": time.strftime("%Y-%m-%d %H:%M", time.localtime(t)),
                 "on": now - self.alive.get(n, {}).get("at", -1e9) < ALIVE_FOR,
                 "playing": bool(self.alive.get(n, {}).get("playing"))} for n, sc, c, g, t, r, o, v in rows]

    def alive_ping(self, by: str, info: dict) -> dict:
        now = time.monotonic()
        with self.claims_lock:
            self._seen(by, info, now)
            faster = self._faster(by, "bg", now)
            on = sum(1 for a in self.alive.values() if now - a["at"] < ALIVE_FOR)
        mine = self.alive.get(by, {}).get("speed", 0.0)
        with self.lock:  # its place in the chart of every computer that's been on (by score)
            above, of = self.db.execute("SELECT SUM(score > ?), COUNT(*) FROM computers WHERE score > 0",
                                        (mine,)).fetchone()
        chart = [{"name": c["name"].rsplit("-", 1)[0], "score": c["score"], "cpu": c["cpu"], "gpu": c["gpu"], "ram": c["ram"], "os": c["os"], "test": c["test"],
                  "on": c["on"], "me": c["name"] == by} for c in self.computers()[:10] if c["score"] and c["score"] > 0]
        return {"faster": faster, "on": on, "rank": (above or 0) + 1 if mine > 0 else 0, "of": of or 0,
                "chart": chart}

    def claim(self, name: str, by: str, info: dict | None = None) -> dict:
        """A computer about to make a picture asks first, so no two make the same one. state: "have" (it's here:
        fetch it), "busy" (another is making it, or it's left to a faster computer on; left: for how many seconds
        at most), "yours" (go ahead). The work goes to the fastest computer on: a slower one is told "busy" (an
        old picture: while the faster one has nothing else to do; one on the screen: for DEFER s, till the faster
        one asks for it too); a faster one asking for what a slower one began less than TAKEOVER s ago gets it,
        and the slower one, asking again while it works, hears "busy" and stops (later on it finishes it). The one making it asks again every few seconds."""
        if os.path.exists(os.path.join(self.dir, name)):
            return {"state": "have"}
        now = time.monotonic()
        info = info or {}
        kind = str(info.get("kind", ""))
        with self.claims_lock:
            me = self._seen(by, info, now) if info else self.alive.get(by, {"speed": 0.0})
            speed = me.get("speed", 0.0)
            who, until, theirs, began = self.claims.get(name) or ("", 0.0, 0.0, 0.0)
            if until > now and who != by:
                if speed > theirs * FASTER and info.get("able", True) and now - began < TAKEOVER:
                    self.claims[name] = (by, now + CLAIM_TTL, speed, now)  # (taken over from the slower one)
                    return {"state": "yours"}
                return {"state": "busy", "left": round(until - now)}
            if until > now:  # (its own, asked again while making it)
                self.claims[name] = (by, now + CLAIM_TTL, speed, began)
                return {"state": "yours"}
            if self.server_on(now) and SERVER_KINDS.match(kind) and name not in self.failed:
                # the server makes it: the app sends the original once (job: True) and waits for the picture
                return {"state": "busy", "left": CLAIM_TTL, "faster": "server", "job": name not in self.jobs}
            faster = self._faster(by, kind, now)
            if faster:
                if kind == "bg":
                    return {"state": "busy", "left": CLAIM_TTL, "faster": faster}
                wait = self.deferred.setdefault(name, now + DEFER)
                if now < wait:
                    return {"state": "busy", "left": round(wait - now) + 1, "faster": faster}
            if len(self.claims) >= CLAIMS_MAX or len(self.deferred) >= CLAIMS_MAX:
                self.claims = {k: v for k, v in self.claims.items() if v[1] > now}
                self.deferred = {k: v for k, v in self.deferred.items() if v > now - DEFER}
                if len(self.claims) >= CLAIMS_MAX:  # (flooded: nobody is told to wait)
                    return {"state": "yours"}
            self.claims[name] = (by, now + CLAIM_TTL, speed, now)
            self.deferred.pop(name, None)
        return {"state": "yours"}

    def server_on(self, now: float | None = None) -> bool:
        return (time.monotonic() if now is None else now) - self.server_at < 20

    def put_job(self, name: str, meta: dict, data: bytes) -> int:
        """An app's original for the server to make `name` from."""
        if os.path.exists(os.path.join(self.dir, name)):
            return 409
        with self.claims_lock:
            if name in self.jobs:
                return 204
            if len(self.jobs) >= JOBS_MAX:
                return 507
            self.jobs[name] = (meta, data, time.monotonic())
            self.jobs_cv.notify_all()
        return 201

    def take_job(self, wait: float = 15) -> tuple | None:
        """The server asks for the next picture (waits up to `wait` s): the ones on a screen first, then a panel's,
        then old covers. It's then the server's (claim), so the app keeps waiting for it."""
        end = time.monotonic() + wait
        with self.claims_lock:
            while True:
                now = time.monotonic()
                self.server_at = now
                self.jobs = {k: v for k, v in self.jobs.items() if now - v[2] < 600}  # (an app gave up by then)
                if self.jobs:
                    rank = lambda k: (str(self.jobs[k][0].get("kind", "")) == "bg",
                                      str(self.jobs[k][0].get("kind", "")).startswith("pic:"), self.jobs[k][2])
                    name = min(self.jobs, key=rank)
                    meta, data, _ = self.jobs.pop(name)
                    self.claims[name] = ("server", now + CLAIM_TTL, 1e9, now)
                    return name, meta, data
                if now >= end:
                    return None
                self.jobs_cv.wait(end - now)

    def job_alive(self, name: str, ok: bool = True) -> None:
        """The server still makes it (every few seconds), or gave up (ok False: anyone's again)."""
        with self.claims_lock:
            self.server_at = time.monotonic()
            if ok:
                self.claims[name] = ("server", time.monotonic() + CLAIM_TTL, 1e9, time.monotonic())
            else:
                self.claims.pop(name, None)
                if len(self.failed) > 5000:
                    self.failed.clear()
                self.failed.add(name)

    def put_file(self, name: str, data: bytes) -> int:
        """HTTP status: 201 kept, 409 there already / not wanted, 400 not a whole picture, 507 full."""
        path = os.path.join(self.dir, name)
        if os.path.exists(path):
            return 409
        if name.endswith(".txt"):
            if len(data) > 4096 or not os.path.exists(path[:-4] + ".jpg"):
                return 409
            try:
                data.decode()
            except UnicodeDecodeError:
                return 400
        elif not (data[:3] == b"\xff\xd8\xff" and data[-2:] == b"\xff\xd9" and 2000 < len(data) <= FILE_MAX):
            return 400
        with self.lock:
            if self.used + len(data) > self.max_bytes:
                return 507
            with open(path + ".part", "wb") as f:
                f.write(data)
            os.replace(path + ".part", path)
            with self.db:
                self.db.execute("INSERT OR IGNORE INTO files (name, size, at) VALUES (?, ?, ?)",
                                (name, len(data), time.time()))
            self.used += len(data)
        return 201

    # --- songs played -----------------------------------------------------------------------------------------
    @staticmethod
    def _text(x, n: int, may_be_none: bool = True) -> bool:
        return (x is None and may_be_none) or (isinstance(x, str) and len(x) <= n)

    def _cover(self, c):
        # (24 Dec 2026: no small YouTube stills; the apps look for a better picture)
        return c if isinstance(c, str) and COVER_HOSTS.match(c) and len(c) <= 500 and not c.endswith("/hqdefault.jpg") else None

    def get_plays(self, since: int) -> dict:
        with self.lock:
            rows = self.db.execute("SELECT seq, at, artist, title, album, show, host, cover, facts FROM plays "
                                   "WHERE seq > ? ORDER BY seq LIMIT ?", (since, PAGE)).fetchall()
        return {"plays": [list(r[1:]) for r in rows], "next": rows[-1][0] if rows else since,
                "more": len(rows) == PAGE}

    def put_plays(self, rows) -> int:
        new = 0
        now = time.time()
        with self.lock, self.db:
            for r in rows if isinstance(rows, list) else []:
                if isinstance(r, list) and 6 <= len(r) < 8:
                    r = r + [None] * (8 - len(r))
                if not (isinstance(r, list) and len(r) == 8 and isinstance(r[0], (int, float))
                        and 1e9 < r[0] < now + 86400 and self._text(r[1], 300, False) and self._text(r[2], 300, False)
                        and all(self._text(x, 500) for x in r[3:])):
                    continue
                at, artist, title, album, show, host, cover, facts = r
                cover = self._cover(cover)
                same = self.db.execute("SELECT seq, at, artist, title, album, show, host, cover, facts FROM plays "
                                       "WHERE lower(artist) = lower(?) AND lower(title) = lower(?) AND at BETWEEN ? "
                                       "AND ? LIMIT 1", (artist, title, at - SAME, at + SAME)).fetchone()
                if same:  # the same play from another app: only what it lacked, then sent out again (a new seq)
                    o = list(same[1:])
                    merged = o[:3] + [o[3] or album, o[4] or show, o[5] or host, o[6] or cover, o[7] or facts]
                    if merged != o:
                        self.db.execute("DELETE FROM plays WHERE seq = ?", (same[0],))
                        self.db.execute("INSERT INTO plays (at, artist, title, album, show, host, cover, facts) "
                                        "VALUES (?, ?, ?, ?, ?, ?, ?, ?)", merged)
                    continue
                self.db.execute("INSERT INTO plays (at, artist, title, album, show, host, cover, facts) VALUES "
                                "(?, ?, ?, ?, ?, ?, ?, ?)", (at, artist, title, album, show, host, cover, facts))
                new += 1
        return new

    # --- track info -------------------------------------------------------------------------------------------
    def _next(self) -> int:
        n = (self.db.execute("SELECT n FROM counter WHERE name = 'songinfo'").fetchone() or (0,))[0] + 1
        self.db.execute("INSERT OR REPLACE INTO counter VALUES ('songinfo', ?)", (n,))
        return n

    def get_songinfo(self, since: int) -> dict:
        with self.lock:
            rows = self.db.execute("SELECT seq, artist, title, album, cover, facts, shown_artist, shown_title FROM "
                                   "songinfo WHERE seq > ? ORDER BY seq LIMIT ?", (since, PAGE)).fetchall()
        # as the app's History.info_export: [artist, title, album, cover, facts, at, shown_artist, shown_title]
        return {"songs": [[r[1], r[2], r[3], r[4], r[5], 0, r[6], r[7]] for r in rows],
                "next": rows[-1][0] if rows else since, "more": len(rows) == PAGE}

    def put_songinfo(self, rows) -> int:
        n = 0
        with self.lock, self.db:
            for r in rows if isinstance(rows, list) else []:
                if not (isinstance(r, list) and len(r) in (6, 8) and self._text(r[0], 300, False)
                        and self._text(r[1], 300, False) and all(self._text(x, 500) for x in r[2:5] + r[6:])):
                    continue
                artist, title, album, cover, facts = r[0].lower(), r[1].lower(), r[2], self._cover(r[3]), r[4]
                shown = (r[6], r[7]) if len(r) == 8 else (None, None)
                old = self.db.execute("SELECT album, cover, facts, shown_artist, shown_title FROM songinfo WHERE "
                                      "artist = ? AND title = ?", (artist, title)).fetchone()
                if old is None:
                    self.db.execute("INSERT INTO songinfo VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                                    (self._next(), artist, title, album, cover, facts, *shown))
                    n += 1
                    continue
                merged = (old[0] or album, old[1] or cover, old[2] if old[2] else (facts or old[2]),
                          old[3] or shown[0], old[4] or shown[1])
                if merged != tuple(old):  # something new for it: sent out again
                    self.db.execute("UPDATE songinfo SET seq = ?, album = ?, cover = ?, facts = ?, shown_artist = ?, "
                                    "shown_title = ? WHERE artist = ? AND title = ?",
                                    (self._next(), *merged, artist, title))
                    n += 1
        return n

    # --- song and album names in Czech (what an app's translation service made of them; the first one stays) ---
    def get_titles(self, since: int, by: bool = False) -> dict:
        """by: rows with who translated them, [name, Czech, credit or None] (apps from 0.49.77; older ones: pairs)."""
        with self.lock:
            rows = self.db.execute("SELECT seq, name, cs, by FROM titles WHERE seq > ? ORDER BY seq LIMIT ?",
                                   (since, PAGE)).fetchall()
        return {"titles": [[r[1], r[2], _credit_load(r[3])] if by else [r[1], r[2]] for r in rows],
                "next": rows[-1][0] if rows else since, "more": len(rows) == PAGE}

    def put_titles(self, rows, by: dict | None = None) -> int:
        """[[name, Czech]] or [[name, Czech, credit]]; by: the credit for all of them (when the rows have none)."""
        n = 0
        with self.lock, self.db:
            for r in rows if isinstance(rows, list) else []:
                if not (isinstance(r, list) and len(r) in (2, 3) and self._text(r[0], 200, False)
                        and self._text(r[1], 300, False) and r[0] and r[1] and r[0].isascii() and r[0] == r[0].lower()):
                    continue
                credit = _credit_ok(r[2]) if len(r) == 3 else None
                credit = credit or _credit_ok(by)
                row = self.db.execute("SELECT by FROM titles WHERE name = ?", (r[0],)).fetchone()
                if row:
                    if credit and not row[0]:  # (who made one known before: told by an app from 0.49.77)
                        self.db.execute("UPDATE titles SET by = ? WHERE name = ?",
                                        (json.dumps(credit, ensure_ascii=False), r[0]))
                    continue
                seq = (self.db.execute("SELECT n FROM counter WHERE name = 'titles'").fetchone() or (0,))[0] + 1
                self.db.execute("INSERT OR REPLACE INTO counter VALUES ('titles', ?)", (seq,))
                self.db.execute("INSERT INTO titles (seq, name, cs, by) VALUES (?, ?, ?, ?)",
                                (seq, r[0], r[1], json.dumps(credit, ensure_ascii=False) if credit else None))
                n += 1
        return n

    # --- a name on an app's screen with no Czech, translated right away (DeepL and the free service used up) ----
    def translate(self, rows) -> dict:
        """[[title_key, name as shown], ...] -> {"cs": {title_key: Czech}} ('' = needs none). Known ones from the
        titles table (or tr_none); the rest asked of Claude (Claude Code on this computer, `claude -p`, no tools)
        and stored: a Czech goes into titles, so every app gets it with its next round anyway."""
        want = {}
        for r in rows if isinstance(rows, list) else []:
            if (isinstance(r, list) and len(r) == 2 and self._text(r[0], 200, False) and self._text(r[1], 200, False)
                    and r[0] and r[1] and r[0].isascii() and r[0] == r[0].lower()):
                want[r[0]] = r[1]
            if len(want) >= TR_BATCH:
                break
        out = self._tr_known(want)
        todo = {k: v for k, v in want.items() if k not in out}
        if todo and time.monotonic() - self.server_tr_at < 60:  # the server translates, any hour
            end = time.monotonic() + TR_WAIT
            with self.tr_cv:
                for k, v in todo.items():
                    self.tr_queue.setdefault(k, v)
                self.tr_cv.notify_all()
                while time.monotonic() < end and any(k in self.tr_queue for k in todo):
                    self.tr_cv.wait(end - time.monotonic())
            out.update(self._tr_known(todo))
            return {"cs": out}
        claude = tr_claude()
        if not TR_HOURS[0] <= time.localtime().tm_hour < TR_HOURS[1]:
            return {"cs": out}  # (outside the hours: tools/hand_translate.py's morning run takes them from plays)
        if not todo or not claude:
            return {"cs": out}
        with self.tr_lock:
            out.update(self._tr_known(todo))  # (asked meanwhile by another app)
            todo = {k: v for k, v in todo.items() if k not in out}
            day, n = self.tr_day
            if day != time.strftime("%Y-%m-%d"):
                day, n = time.strftime("%Y-%m-%d"), 0
            if not todo or n + len(todo) > TR_DAY:
                return {"cs": out}
            self.tr_day = (day, n + len(todo))
            shown = list(todo.values())
            credit = dict(CLAUDE_CREDIT)
            try:
                r = subprocess.run([claude, "-p", "--model", TR_MODEL, "--tools", "", "--no-session-persistence", "--output-format", "json"],
                                   input=TR_PROMPT + json.dumps(shown, ensure_ascii=False), capture_output=True,
                                   text=True, timeout=240, cwd="/tmp")
                full = json.loads(r.stdout) if r.returncode == 0 else {}
                used = re.match(r"claude-([a-z]+)-(\d+)(?:-(\d{1,2}))?(?!\d)", next(iter(full.get("modelUsage") or {}), ""))
                if used:  # (the model by name, for the credits: "Claude Haiku 5.5 (Anthropic)")
                    credit["svc"] = (f"Claude {used.group(1).title()} {used.group(2)}"
                                     + (f".{used.group(3)}" if used.group(3) else "") + " (Anthropic)")
                m = re.search(r"\{.*\}", str(full.get("result") or ""), re.S)
                got = json.loads(m.group(0)) if r.returncode == 0 and m else {}
            except (OSError, ValueError, subprocess.SubprocessError) as e:
                print(f"translate: {e}", flush=True)
                got = {}
            back = {v: k for k, v in todo.items()}
            new, none = [], []
            for name, cs in got.items() if isinstance(got, dict) else []:
                if name not in back or not isinstance(cs, str) or len(cs) > 300:
                    continue
                cs = cs.strip()
                if re.sub(r"\W+", "", cs.lower()) == re.sub(r"\W+", "", name.lower()):
                    cs = ""
                out[back[name]] = cs
                (new.append([back[name], cs]) if cs else none.append(back[name]))
            if new:
                self.put_titles(new, credit)
            with self.lock, self.db:
                self.db.executemany("INSERT OR REPLACE INTO tr_none VALUES (?, ?)", [(k, time.time()) for k in none])
            print(f"translate: {len(shown)} asked, {len(new)} translated, {len(none)} need none", flush=True)
        return {"cs": out}

    def take_tr(self, wait: float = 30) -> dict:
        """The server's translator asks for names (title_key -> name, TR_BATCH at most; waits up to `wait` s)."""
        end = time.monotonic() + wait
        with self.tr_cv:
            while True:
                self.server_tr_at = time.monotonic()
                if self.tr_queue:
                    return dict(list(self.tr_queue.items())[:TR_BATCH])
                if time.monotonic() >= end:
                    return {}
                self.tr_cv.wait(end - time.monotonic())

    def put_tr(self, got: dict) -> int:
        """The server's Czech for names it was given (title_key -> Czech, '' = needs none; or {"cs": that, "by":
        the server's computer, card and model})."""
        new, none = [], []
        by = None
        if isinstance(got, dict) and isinstance(got.get("cs"), dict):
            by, got = got.get("by"), got["cs"]
        with self.tr_cv:
            for k, cs in got.items() if isinstance(got, dict) else []:
                if k not in self.tr_queue or not isinstance(cs, str) or len(cs) > 300:
                    continue
                name = self.tr_queue.pop(k)
                cs = cs.strip()
                if re.sub(r"\W+", "", cs.lower()) == re.sub(r"\W+", "", name.lower()):
                    cs = ""
                (new.append([k, cs]) if cs else none.append(k))
            self.tr_cv.notify_all()
        if new:
            self.put_titles(new, by)
        with self.lock, self.db:
            self.db.executemany("INSERT OR REPLACE INTO tr_none VALUES (?, ?)", [(k, time.time()) for k in none])
        print(f"translate (server): {len(new)} translated, {len(none)} need none", flush=True)
        return len(new)

    def tr_by(self, keys) -> dict:
        """Who translated these names: {title_key: credit}."""
        out = {}
        with self.lock:
            for k in keys:
                row = self.db.execute("SELECT by FROM titles WHERE name = ?", (k,)).fetchone()
                if row and row[0]:
                    out[k] = _credit_load(row[0])
        return out

    def _tr_known(self, want: dict) -> dict:
        out = {}
        with self.lock:
            for k in want:
                row = self.db.execute("SELECT cs FROM titles WHERE name = ?", (k,)).fetchone()
                if row:
                    out[k] = row[0]
                elif self.db.execute("SELECT 1 FROM tr_none WHERE name = ?", (k,)).fetchone():
                    out[k] = ""
        return out

    # --- the name days' famous people (an app's lookup; a newer kind, or one made with TMDB, replaces) ---------
    def get_namesakes(self, since: int) -> dict:
        with self.lock:
            rows = self.db.execute("SELECT seq, name, v, tmdb, people FROM namesakes WHERE seq > ? ORDER BY seq "
                                   "LIMIT 20", (since,)).fetchall()
        return {"namesakes": [[r[1], r[2], r[3], json.loads(r[4])] for r in rows],
                "next": rows[-1][0] if rows else since, "more": len(rows) == 20}

    def put_namesakes(self, rows) -> int:
        n = 0
        with self.lock, self.db:
            for r in rows if isinstance(rows, list) else []:
                if not (isinstance(r, list) and len(r) == 4 and self._text(r[0], 120, False) and r[0]
                        and isinstance(r[1], int) and 0 < r[1] < 1000 and r[2] in (0, 1)
                        and isinstance(r[3], list) and 0 < len(r[3]) <= 60
                        and all(isinstance(q, dict) for q in r[3])):
                    continue
                people = json.dumps(r[3], ensure_ascii=False)
                if len(people) > 60000:
                    continue
                old = self.db.execute("SELECT v, tmdb FROM namesakes WHERE name = ?", (r[0],)).fetchone()
                if old and not (r[1] > old[0] or (r[1] == old[0] and r[2] > old[1])):
                    continue
                seq = (self.db.execute("SELECT n FROM counter WHERE name = 'namesakes'").fetchone() or (0,))[0] + 1
                self.db.execute("INSERT OR REPLACE INTO counter VALUES ('namesakes', ?)", (seq,))
                self.db.execute("INSERT OR REPLACE INTO namesakes VALUES (?, ?, ?, ?, ?)",
                                (seq, r[0], r[1], r[2], people))
                n += 1
        return n

    def stats(self) -> dict:
        with self.lock:
            files = self.db.execute("SELECT COUNT(*) FROM files WHERE name LIKE '%.jpg'").fetchone()[0]
            plays = self.db.execute("SELECT COUNT(*) FROM plays").fetchone()[0]
            songs = self.db.execute("SELECT COUNT(*) FROM songinfo").fetchone()[0]
        return {"id": "hub", "hub": 1, "pictures": files, "bytes": self.used, "max_bytes": self.max_bytes,
                "plays": plays, "songs": songs}


def tr_claude() -> str | None:
    """Claude Code's command here (the hub runs as a systemd user service: its PATH lacks the user's own bins)."""
    for c in (shutil.which("claude"), os.path.expanduser("~/.local/share/mise/command-wrappers/bin/claude"),
              os.path.expanduser("~/.local/bin/claude"), os.path.expanduser("~/.claude/local/claude")):
        if c and os.access(c, os.X_OK):
            return c
    return None


def serve(hub: Hub, port: int) -> None:
    hits: dict[str, deque] = defaultdict(deque)
    hits_lock = threading.Lock()

    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *_):
            pass

        def _who(self) -> str:  # behind a tunnel every request comes from it: the real address in a header
            return (self.headers.get("Cf-Connecting-IP") or self.headers.get("X-Forwarded-For", "").split(",")[0]
                    or self.client_address[0]).strip()

        def _allowed(self) -> bool:
            if self.client_address[0] == "127.0.0.1" and not (self.headers.get("X-Forwarded-For")
                                                              or self.headers.get("Cf-Connecting-IP")):
                return True  # the app on this computer itself (straight, not through the tunnel)
            now = time.monotonic()
            with hits_lock:
                q = hits[self._who()]
                while q and q[0] < now - RATE[1]:
                    q.popleft()
                if len(q) >= RATE[0]:
                    self._send(429, b"")
                    return False
                q.append(now)
                if len(hits) > 10000:
                    hits.clear()
            return True

        def _send(self, code: int, body: bytes, kind: str = "application/octet-stream") -> None:
            self.send_response(code)
            self.send_header("Content-Type", kind)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def _server(self) -> bool:
            """The Rádio Beat server's requests carry the hub's token."""
            import hmac
            if hmac.compare_digest(self.headers.get("X-Token", ""), hub.token):
                return True
            self._send(403, b"")
            return False

        def _json(self, obj) -> None:
            self._send(200, json.dumps(obj, ensure_ascii=False).encode(), "application/json")

        def _since(self) -> int:
            try:
                return max(0, int(self.path.split("since=", 1)[1].split("&")[0]))
            except (IndexError, ValueError):
                return 0

        def _body(self, limit: int):
            n = int(self.headers.get("Content-Length") or 0)
            if not 0 < n <= limit:
                self._send(413 if n > limit else 400, b"")
                return None
            return self.rfile.read(n)

        def do_GET(self):
            if not self._allowed():
                return
            p = self.path
            if p in ("/", "/radio-beat/v1/hello"):
                return self._json(hub.stats())
            if p.startswith("/radio-beat/v1/computers"):
                return self._json(hub.computers())
            if p.startswith("/radio-beat/v1/list"):
                return self._json(hub.list_files(self._since()))
            if p.startswith("/radio-beat/v1/plays"):
                return self._json(hub.get_plays(self._since()))
            if p.startswith("/radio-beat/v1/songinfo"):
                return self._json(hub.get_songinfo(self._since()))
            if p.startswith("/radio-beat/v1/titles"):
                return self._json(hub.get_titles(self._since(), "by=1" in self.path))
            if p.startswith("/radio-beat/v1/namesakes"):
                return self._json(hub.get_namesakes(self._since()))
            if p.startswith("/radio-beat/v1/server/"):
                if not self._server():
                    return
                if p.startswith("/radio-beat/v1/server/job"):
                    got = hub.take_job()
                    if not got:
                        return self._send(204, b"")
                    name, meta, data = got
                    self.send_response(200)
                    self.send_header("Content-Type", "application/octet-stream")
                    self.send_header("X-Job", json.dumps({"name": name, **meta}, ensure_ascii=True))
                    self.send_header("Content-Length", str(len(data)))
                    self.end_headers()
                    return self.wfile.write(data)
                if p.startswith("/radio-beat/v1/server/tr"):
                    return self._json(hub.take_tr())
                return self._send(404, b"")
            name = p.rsplit("/", 1)[-1]
            if p.startswith("/radio-beat/v1/file/") and NAME.match(name):
                try:
                    with open(os.path.join(hub.dir, name), "rb") as f:
                        return self._send(200, f.read(), "image/jpeg" if name.endswith(".jpg") else "text/plain")
                except OSError:
                    pass
            self._send(404, b"")

        def do_PUT(self):
            if not self._allowed():
                return
            p = self.path
            if p == "/radio-beat/v1/translate":
                body = self._body(64 << 10)
                if body is None:
                    return
                try:
                    got = hub.translate(json.loads(body))
                    got["by"] = hub.tr_by(k for k, v in got.get("cs", {}).items() if v)
                    return self._json(got)
                except ValueError:
                    return self._send(400, b"")
            if p in ("/radio-beat/v1/plays", "/radio-beat/v1/songinfo", "/radio-beat/v1/titles",
                     "/radio-beat/v1/namesakes"):
                body = self._body(BODY_MAX)
                if body is None:
                    return
                try:
                    rows = json.loads(body)
                except ValueError:
                    return self._send(400, b"")
                got = (hub.put_plays(rows) if p.endswith("plays") else hub.put_titles(rows) if p.endswith("titles")
                       else hub.put_namesakes(rows) if p.endswith("namesakes") else hub.put_songinfo(rows))
                return self._json({"new": got})
            if p == "/radio-beat/v1/alive":
                body = self._body(512)
                if body is None:
                    return
                try:
                    info = json.loads(body)
                    by = str(info.get("by", ""))[:80]
                except (ValueError, AttributeError):
                    return self._send(400, b"")
                return self._json(hub.alive_ping(by, info))
            name = p.rsplit("/", 1)[-1]
            if p.startswith("/radio-beat/v1/job/") and NAME.match(name):  # an app's original for the server
                body = self._body(JOB_MAX + 4096)
                if body is None:
                    return
                head, _, data = body.partition(b"\n")
                try:
                    meta = json.loads(head)
                    if not SERVER_KINDS.match(str(meta.get("kind", ""))):
                        raise ValueError
                except (ValueError, AttributeError):
                    return self._send(400, b"")
                return self._send(hub.put_job(name, meta, data), b"")
            if p.startswith("/radio-beat/v1/server/"):
                if not self._server():
                    return
                if p.startswith("/radio-beat/v1/server/tr"):
                    body = self._body(BODY_MAX)
                    if body is None:
                        return
                    try:
                        return self._json({"new": hub.put_tr(json.loads(body))})
                    except ValueError:
                        return self._send(400, b"")
                if p.startswith("/radio-beat/v1/server/alive/") and NAME.match(name):
                    hub.job_alive(name, ok=True)
                    return self._send(204, b"")
                if p.startswith("/radio-beat/v1/server/failed/") and NAME.match(name):
                    hub.job_alive(name, ok=False)
                    return self._send(204, b"")
                return self._send(404, b"")
            if p.startswith("/radio-beat/v1/shot/") and LOG_ID.match(name):
                body = self._body(SHOT_MAX)
                if body is None:
                    return
                return self._send(hub.put_shot(name, body), b"")
            if p.startswith("/radio-beat/v1/log/") and LOG_ID.match(name):
                body = self._body(LOG_MAX)
                if body is None:
                    return
                return self._send(hub.put_log(name, body), b"")
            if p.startswith("/radio-beat/v1/claim/") and NAME.match(name):
                body = self._body(512)
                if body is None:
                    return
                try:
                    info = json.loads(body)
                    by = str(info.get("by", ""))[:80]
                except (ValueError, AttributeError):
                    return self._send(400, b"")
                return self._json(hub.claim(name, by, info))
            if not (p.startswith("/radio-beat/v1/file/") and NAME.match(name)):
                return self._send(400, b"")
            body = self._body(FILE_MAX)
            if body is None:
                return
            self._send(hub.put_file(name, body), b"")

    server = http.server.ThreadingHTTPServer(("127.0.0.1", port), Handler)  # (only the tunnel reaches it)
    server.daemon_threads = True
    print(f"Rádio Beat hub on 127.0.0.1:{port}, {hub.stats()}", flush=True)
    server.serve_forever()


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--port", type=int, default=48766)
    ap.add_argument("--data", default=os.path.expanduser("~/.local/share/radio-beat-hub"))
    ap.add_argument("--max-gb", type=float, default=20.0)
    a = ap.parse_args()
    os.makedirs(a.data, exist_ok=True)
    try:
        serve(Hub(a.data, int(a.max_gb * 2**30)), a.port)
    except KeyboardInterrupt:
        sys.exit(0)


if __name__ == "__main__":
    main()
