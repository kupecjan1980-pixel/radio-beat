#!/usr/bin/env python3
"""Once, after a change to how a song's first release is found (0.49.9: albums MusicBrainz has no date for,
releases after the artist's death): every song in the shared history worked out again, and the stored line
("Poprvé vydáno …") corrected wherever it changed, in this computer's history, the hub's and (with --deskmini) the
DeskMini's. MusicBrainz allows a request a second, so it takes hours; run as a service:

  systemd-run --user --unit radio-beat-refacts python3 tools/refresh_facts.py --deskmini
  journalctl --user -u radio-beat-refacts -f      progress; changes in ~/.cache/radio-beat/refacts.log
"""
import importlib.util
import json
import os
import sqlite3
import subprocess
import sys
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HUB_DB = os.path.expanduser("~/.local/share/radio-beat-hub/hub.db")
LOG = os.path.expanduser("~/.cache/radio-beat/refacts.log")
DONE = os.path.expanduser("~/.cache/radio-beat/refacts-done.json")  # (picks up where it stopped)
DESKMINI = "bazzite@100.110.202.42"


def load_app():
    deskmini = "--deskmini" in sys.argv
    sys.argv = ["radio_beat"]
    spec = importlib.util.spec_from_file_location("rb", os.path.join(REPO, "radio_beat.py"))
    rb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rb)
    return rb, deskmini


def main() -> int:
    rb, deskmini = load_app()
    local = os.path.join(rb.DATA_DIR, "history.db")
    hub = sqlite3.connect(HUB_DB, timeout=30)
    songs = hub.execute("SELECT artist, title, facts FROM plays WHERE facts LIKE 'Poprvé vydáno%' OR facts LIKE "
                        "'Album vydáno%' OR facts LIKE 'Nahráno%' GROUP BY lower(artist), lower(title) "
                        "ORDER BY max(at) DESC").fetchall()
    try:
        done = set(json.load(open(DONE)))
    except (OSError, ValueError):
        done = set()
    print(f"refacts: {len(songs)} songs, {len(done)} done before", flush=True)
    changed = []
    for n, (artist, title, old) in enumerate(songs, 1):
        key = f"{artist.lower()}|{title.lower()}"
        if key in done:
            continue
        try:
            new = rb.track_facts(artist, title, None)
        except Exception as e:  # (one song's trouble doesn't stop the rest)
            print(f"refacts: {artist} – {title}: {e!r}", flush=True)
            continue
        if not new:  # MusicBrainz not reached, or nothing known: left as it was, tried again another time
            time.sleep(5)
            continue
        if new != old:
            for path in (HUB_DB, local):
                db = sqlite3.connect(path, timeout=30)
                db.execute("UPDATE plays SET facts = ? WHERE lower(artist) = lower(?) AND lower(title) = lower(?)",
                           (new, artist, title))
                db.commit()
                db.close()
            changed.append((artist, title, new))
            with open(LOG, "a", encoding="utf-8") as f:
                f.write(f"{artist} – {title}\n  bylo: {old}\n  teď:  {new}\n")
            print(f"refacts: [{n}/{len(songs)}] {artist} – {title}: {old} -> {new}", flush=True)
        done.add(key)
        if n % 20 == 0:
            json.dump(sorted(done), open(DONE, "w"))
            print(f"refacts: {n}/{len(songs)}, {len(changed)} changed", flush=True)
    json.dump(sorted(done), open(DONE, "w"))
    print(f"refacts: finished, {len(changed)} changed", flush=True)
    if deskmini and changed:  # the same corrections in the DeskMini's history
        sql = "".join("UPDATE plays SET facts = '%s' WHERE lower(artist) = lower('%s') AND lower(title) = lower('%s');\n"
                      % tuple(x.replace("'", "''") for x in (new, a, t)) for a, t, new in changed)
        code = ("import sqlite3,sys,os; db=sqlite3.connect(os.path.expanduser('~/.local/share/radio-beat/history.db'),"
                "timeout=30); db.executescript(sys.stdin.read()); db.commit()")
        r = subprocess.run(["ssh", "-o", "ConnectTimeout=15", DESKMINI, f'python3 -c "{code}"'],
                           input=sql, text=True, capture_output=True)
        print(f"refacts: DeskMini: {'done' if r.returncode == 0 else 'failed: ' + r.stderr[-200:]}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
