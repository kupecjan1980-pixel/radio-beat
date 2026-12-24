#!/usr/bin/env python3
"""Daily: the names in this computer's history that still have no Czech (DeepL out of its month's share, the free
service out of its day's) are translated by Claude (Claude Code, `claude -p`, no tools: text in, JSON out), added
to titles_cs.json and released as a new version, so every computer gets them. The user: "better something than
nothing". Run by the radio-beat-translate.timer (systemd --user); by hand: tools/hand_translate.py [--dry-run].

Claude only answers with JSON; this script checks it and does the merging and the git work itself. Nothing is
pushed when the working tree has other changes (a session working on the code), or when nothing was translated.
"""
import importlib.util
import json
import os
import re
import sqlite3
import subprocess
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BATCH = 120
EXTRA_DBS = [a for i, a in enumerate(sys.argv) if i and sys.argv[i - 1] == "--db"]  # load_app() resets argv
PROMPT = """You translate the names of songs, albums, bands and performers for a Czech radio app. The app shows them as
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


def load_app():
    sys.argv = ["radio_beat"]
    spec = importlib.util.spec_from_file_location("rb", os.path.join(REPO, "radio_beat.py"))
    rb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rb)
    return rb


def untranslated(rb) -> dict:
    """title_key -> a name as the history has it, for the names with no Czech anywhere yet. Reads this
    computer's history and the hub's (radio_beat_hub.py on this PC: plays from every computer, the DeskMini
    too), plus any history.db given with --db PATH."""
    dbs = [os.path.join(rb.DATA_DIR, "history.db"), os.path.expanduser("~/.local/share/radio-beat-hub/hub.db")]
    dbs += EXTRA_DBS
    names = []
    for path in dbs:
        if not os.path.exists(path):
            continue
        db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
        for table, cols in (("plays", ("artist", "title", "album")), ("names", ("shown_artist", "shown_title")),
                            ("songinfo", ("album", "shown_artist", "shown_title"))):
            for col in cols:
                try:
                    names += [r[0] for r in db.execute(f"SELECT DISTINCT {col} FROM {table} WHERE {col} <> ''")]
                except sqlite3.Error:
                    pass
        db.close()
    got, out = rb.titles_got(), {}
    for n in names:
        k = rb.title_key(n or "")
        if k and k.isascii() and rb.title_hand(k) is None and not got.get(k):
            out.setdefault(k, n)
    return out


MODEL = ["Claude Haiku"]  # which model answered ("Claude Haiku 5.5"), for the credits: titles_who.json


def ask_claude(names: list) -> dict:
    r = subprocess.run(["claude", "-p", "--model", "haiku", "--tools", "", "--no-session-persistence", "--output-format", "json"],
                       input=PROMPT + json.dumps(names, ensure_ascii=False), capture_output=True, text=True,
                       timeout=900, cwd="/tmp")
    if r.returncode != 0:
        raise RuntimeError(f"claude failed: {(r.stderr or r.stdout).strip()[-300:]}")
    full = json.loads(r.stdout)
    text = str(full.get("result") or "").strip()
    used = re.match(r"claude-([a-z]+)-(\d+)(?:-(\d{1,2}))?(?!\d)", next(iter(full.get("modelUsage") or {}), ""))
    if used:
        MODEL[0] = f"Claude {used.group(1).title()} {used.group(2)}" + (f".{used.group(3)}" if used.group(3) else "")
    m = re.search(r"\{.*\}", text, re.S)
    if not m:
        raise RuntimeError(f"no JSON in the answer: {text[:200]}")
    data = json.loads(m.group(0))
    return {k: v.strip() for k, v in data.items()
            if isinstance(k, str) and isinstance(v, str) and k in names and len(v) <= 300}


def git(*args, check=True) -> str:
    return subprocess.run(["git", *args], cwd=REPO, check=check, capture_output=True, text=True).stdout


def main() -> int:
    dry = "--dry-run" in sys.argv
    if git("status", "--porcelain", "--untracked-files=no").strip():
        print("radio-beat-translate: the working tree has changes, skipped today")
        return 0
    git("pull", "-q", "--rebase")
    rb = load_app()
    todo = untranslated(rb)
    print(f"radio-beat-translate: {len(todo)} names without Czech")
    if not todo:
        return 0
    shown = list(todo.values())
    answers = {}
    for i in range(0, len(shown), BATCH):
        try:
            answers.update(ask_claude(shown[i:i + BATCH]))
        except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
            print(f"radio-beat-translate: batch {i // BATCH + 1}: {e}")
    path = os.path.join(REPO, "titles_cs.json")
    with open(path, encoding="utf-8") as f:
        table = json.load(f)
    added = empty = 0
    for name, cs in answers.items():
        k = rb.title_key(name)
        if not k or k in table:
            continue
        if cs and rb.norm(cs) == rb.norm(k):
            cs = ""  # the same words back
        table[k] = cs
        added += bool(cs)
        empty += not cs
    print(f"radio-beat-translate: {added} translated, {empty} need none")
    if dry or not (added or empty):
        if dry:
            for name, cs in list(answers.items())[:40]:
                print(f"  {name} -> {cs}")
        return 0
    with open(path, "w", encoding="utf-8") as f:
        f.write(json.dumps(dict(sorted(table.items())), ensure_ascii=False, indent=0) + "\n")
    who_path = os.path.join(REPO, "titles_who.json")
    with open(who_path, encoding="utf-8") as f:
        who = json.load(f)
    mine = {rb.title_key(n) for n in answers}
    who[MODEL[0]] = sorted(set(who.get(MODEL[0], [])) | {k for k in mine if table.get(k) and k not in rb.TITLES_CS})
    with open(who_path, "w", encoding="utf-8") as f:
        f.write(json.dumps(who, ensure_ascii=False, indent=0) + "\n")
    # a new version: APP_VERSION +1, a CHANGELOG line, tag and release (like every Rádio Beat change)
    src_path = os.path.join(REPO, "radio_beat.py")
    src = open(src_path, encoding="utf-8").read()
    old = re.search(r'^APP_VERSION = "(\d+)\.(\d+)\.(\d+)"', src, re.M)
    new = f"{old.group(1)}.{old.group(2)}.{int(old.group(3)) + 1}"
    open(src_path, "w", encoding="utf-8").write(src.replace(old.group(0), f'APP_VERSION = "{new}"', 1))
    import datetime
    today = datetime.date.today().isoformat()
    log_path = os.path.join(REPO, "CHANGELOG.md")
    log = open(log_path, encoding="utf-8").read()
    first = re.search(r"^- \*\*\d+\.\d+\.\d+\*\*", log, re.M)
    line = (f"- **{new}** ({today}) Automaticky přeložené názvy (Claude, když DeepL i bezplatná služba nestačí): "
            f"{added} nových písní, alb a kapel z historie dostalo český překlad"
            + (f", {empty} překlad nepotřebuje" if empty else "") + "\n\n")
    open(log_path, "w", encoding="utf-8").write(log[:first.start()] + line + log[first.start():])
    git("add", "titles_cs.json", "titles_who.json", "radio_beat.py", "CHANGELOG.md")
    git("commit", "-q", "-m", f"{new}: {added} names translated automatically (daily Claude job)\n\n"
        "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>")
    git("tag", "-a", f"v{new}", "-m", f"Rádio Beat {new}")
    git("push", "-q")
    git("push", "-q", "origin", f"v{new}")
    subprocess.run(["gh", "release", "create", f"v{new}", "--title", f"Rádio Beat {new}", "--notes",
                    f"Automaticky přeložené názvy: {added} nových písní, alb a kapel."
                    + open(os.path.join(REPO, "tools", "release_footer.md"), encoding="utf-8").read()],
                   cwd=REPO, check=False)
    print(f"radio-beat-translate: released {new}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
