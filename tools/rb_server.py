#!/usr/bin/env python3
"""Rádio Beat server (2026-12-21, the Volta PC in the attic, always on): makes every picture for every Rádio Beat
and translates every new name, on one graphics card (the Radeon VII), so the computers that play don't.

Pictures: an app about to enhance a picture asks the hub (claim); while this server is on, the hub tells it to send
the original here and wait. This server takes the originals from the hub one by one, runs the app's own Enhancer on
them (the same steps and code as in the app, so the pictures look the same as made anywhere else) and gives the
result to the hub, where the waiting app fetches it. Off (or failing): the apps make their pictures themselves.

Names: an app showing a name with no Czech asks the hub; while this server is on, the hub hands the name over and
this server asks a local language model (llama.cpp on the Radeon VII, the same instructions the hub gives Claude).

A second card (2026-12-24, the user: rather something than nothing): the same program again with --gpu "TITAN V"
--llm "" and folders of its own (XDG_CACHE_HOME, XDG_DATA_HOME, TMPDIR: a starting Enhancer clears old temporary ones). Both take pictures from the hub's one queue, so
each is made once. An NVIDIA card with a CUDA program on it (tapes, photos) takes none till that ends.

    rb_server.py --hub URL --token-file FILE [--app DIR] [--gpu NAME] [--llm URL]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request

ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
ap.add_argument("--hub", required=True, help="the hub's address, e.g. https://….ts.net")
ap.add_argument("--token-file", required=True, help="the hub's server-token")
ap.add_argument("--app", default=os.path.expanduser("~/.local/share/radio-beat"), help="where radio_beat.py is")
ap.add_argument("--gpu", default="Radeon VII", help="the Vulkan device to enhance on (part of its name)")
ap.add_argument("--llm", default="http://127.0.0.1:8770", help="llama.cpp server for the names ('' = none)")
ap.add_argument("--llm-gpu", default="", help="the card the language model runs on (for the credits; default: --gpu's)")
a = ap.parse_args()
with open(a.token_file) as f:
    TOKEN = f.read().strip()
HUB = a.hub.rstrip("/")
sys.path.insert(0, a.app)
os.environ.setdefault("OMP_WAIT_POLICY", "passive")

import radio_beat as rb  # noqa: E402  (the app itself: its Enhancer, unchanged)
from gi.repository import GLib  # noqa: E402

UA = {"User-Agent": "RadioBeatServer/1", "X-Token": TOKEN}


def log(*x):
    print(time.strftime("%m-%d %H:%M:%S"), *x, flush=True)


def hub(path: str, data: bytes | None = None, timeout: float = 60):
    req = urllib.request.Request(HUB + path, data=data, method="PUT" if data is not None else "GET", headers=UA)
    return urllib.request.urlopen(req, timeout=timeout)


# --- an NVIDIA card ------------------------------------------------------------------------------------------------
NVIDIA = bool(re.search(r"nvidia|geforce|titan|quadro|rtx|gtx", a.gpu, re.I))


def smi(query: str, *more: str) -> list[list[str]]:
    """nvidia-smi's rows for --gpu's card."""
    try:
        out = subprocess.run(["nvidia-smi", query, "--format=csv,noheader,nounits", *more], capture_output=True,
                             text=True, timeout=20).stdout
    except (OSError, subprocess.SubprocessError):
        return []
    return [[x.strip() for x in line.split(",")] for line in out.splitlines() if line.strip()]


if NVIDIA:
    NV_ID = next((r[0] for r in smi("--query-gpu=index,name") if a.gpu.lower() in r[1].lower()), "0")

    class NvidiaWatch(rb.GpuWatch):
        """The app's watch reads amdgpu's sensors (here: the other card's); this one asks nvidia-smi."""

        def _loop(self) -> None:
            self.dev = self.power = None
            p = None
            try:
                p = subprocess.Popen(["nvidia-smi", "-i", NV_ID, "-lms", "200", "--format=csv,noheader,nounits",
                                      "--query-gpu=utilization.gpu,clocks.gr,clocks.max.gr,power.draw"],
                                     stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
                end = time.monotonic() + 3600
                for line in p.stdout:
                    if not self.run or time.monotonic() > end:
                        break
                    self._memory()
                    try:
                        busy, mhz, top, watts = (float(x) for x in line.split(","))
                    except ValueError:
                        continue
                    self.busy.append(int(busy))
                    self.watts.append(watts)
                    self.top = max(self.top, int(top))
                    if busy:
                        self.mhz.append(int(mhz))
            except OSError:
                pass
            finally:
                if p:
                    p.kill()
                    p.wait()

    rb.GpuWatch = NvidiaWatch


# --- pictures ----------------------------------------------------------------------------------------------------
enh = rb.Enhancer(on_status=lambda t: log("enhancer:", t), on_picture=lambda t, *_: log("picture:", t))
enh.claim = enh.fetch = enh.verify = None  # (this one is the one asked for them: no asking around)


def pick_gpu():
    """The Vulkan device named --gpu (Real-ESRGAN numbers them in vulkaninfo's order)."""
    try:
        out = subprocess.run(["vulkaninfo", "--summary"], capture_output=True, text=True, timeout=60).stdout
    except (OSError, subprocess.SubprocessError):
        out = ""
    names = re.findall(r"deviceName\s*=\s*(.+)", out)
    for i, n in enumerate(names):
        if a.gpu.lower() in n.lower():
            enh.gpu_index, enh.gpu = i, re.sub(r"\s*\(.*\)$", "", n.strip())  # (the app's test keeps it)
            log(f"enhancing on [{i}] {n.strip()}")
            return
    log(f"no Vulkan device named {a.gpu!r} among {names}")


def make(name: str, meta: dict, data: bytes) -> bool:
    kind, key = str(meta["kind"]), str(meta["key"])
    src, size = tuple(meta["src"]), tuple(meta["size"])
    done = threading.Event()
    GLib.idle_add(lambda: (enh.request(kind, key, data, src, size, lambda pic: None), False)[1])
    path = os.path.join(rb.UPSCALED_DIR, name)
    began = time.monotonic()
    while time.monotonic() - began < 900:
        time.sleep(2)
        if int(time.monotonic() - began) % 30 < 2:
            try:
                hub(f"/radio-beat/v1/server/alive/{name}", b"{}", timeout=10).read()
            except OSError:
                pass
        if os.path.exists(path) and kind not in enh.jobs and not enh.running:
            done.set()
            break
        if kind not in enh.jobs and not enh.running and time.monotonic() - began > 5:
            break  # (finished without keeping it here: a quick step only, or it failed)
    if not done.is_set():
        return False
    for n in (name, name[:-4] + ".txt"):
        try:
            with open(os.path.join(rb.UPSCALED_DIR, n), "rb") as f:
                hub(f"/radio-beat/v1/file/{n}", f.read(), timeout=120).read()
        except urllib.error.HTTPError as e:
            if e.code != 409:
                log(f"upload {n}: {e}")
                return n.endswith(".txt")
        except OSError as e:
            log(f"upload {n}: {e}")
            return n.endswith(".txt")
    return True


def vram_free() -> float | None:
    """GB free on the AMD card the pictures are made on (amdgpu sysfs; NVIDIA: nvidia-smi, and none while a CUDA
    program works on it); None: not known (another make)."""
    import glob
    if NVIDIA:
        for row in smi("--query-compute-apps=pid,used_memory", "-i", NV_ID):
            if row[-1].isdigit() and int(row[-1]) > 300:  # (MB; llama.cpp on the other card holds a few here too)
                return 0.0
        free = smi("--query-gpu=memory.free", "-i", NV_ID)
        return float(free[0][0]) / 1024 if free else None
    for d in glob.glob("/sys/class/drm/card[0-9]*/device"):
        try:
            with open(f"{d}/vendor") as f:
                if f.read().strip() != "0x1002":
                    continue
            with open(f"{d}/mem_info_vram_total") as f:
                total = int(f.read())
            with open(f"{d}/mem_info_vram_used") as f:
                used = int(f.read())
        except (OSError, ValueError):
            continue
        return (total - used) / 2**30
    return None


VRAM_NEED = 1.5  # GB free on the card to take pictures; less (another job holds it): the apps make them


def pictures():
    while enh.ai is None:
        time.sleep(2)
    if not enh.ai:
        log("no GPU for the AI: pictures are left to the apps")
        return
    log(f"pictures: ready on {enh.gpu}")
    full = False
    while True:
        free = vram_free()
        if free is not None and free < VRAM_NEED:
            if not full:
                log(f"pictures: only {free:.1f} GB free on the card, left to the apps meanwhile")
            full = True
            time.sleep(30)  # (not asking: the hub sees this server off for pictures, the apps make their own)
            continue
        if full:
            log(f"pictures: {free:.1f} GB free on the card again, taking them")
            full = False
        try:
            r = hub("/radio-beat/v1/server/job", timeout=40)
            if r.status == 204:
                continue
            meta = json.loads(r.headers.get("X-Job") or "{}")
            data = r.read()
        except (OSError, ValueError) as e:
            log(f"hub: {e}")
            time.sleep(10)
            continue
        name = meta.pop("name", "")
        t = time.monotonic()
        try:
            ok = make(name, meta, data)
        except Exception as e:  # never stop over one picture
            log(f"{name}: {e}")
            ok = False
        log(f"{meta.get('kind')} {name[:10]} {'done' if ok else 'FAILED'} in {time.monotonic() - t:.1f} s")
        if not ok:
            try:
                hub(f"/radio-beat/v1/server/failed/{name}", b"{}", timeout=10).read()
            except OSError:
                pass


# --- names -------------------------------------------------------------------------------------------------------
def tr_prompt() -> str:
    """The hub's own instructions for Claude (the same rules, the same examples)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("rbhub", os.path.join(a.app, "radio_beat_hub.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m.TR_PROMPT


def ask_llm(names: list[str]) -> dict:
    body = json.dumps({"messages": [{"role": "user", "content": PROMPT + json.dumps(names, ensure_ascii=False)}],
                       "temperature": 0.3, "max_tokens": 2048, "response_format": {"type": "json_object"}}).encode()
    req = urllib.request.Request(a.llm + "/v1/chat/completions", data=body,
                                 headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=600) as r:
        text = json.loads(r.read())["choices"][0]["message"]["content"]
    m = re.search(r"\{.*\}", text, re.S)
    got = json.loads(m.group(0)) if m else {}
    return got if isinstance(got, dict) else {}


MISSED: dict = {}
CREDIT: dict = {}


def names():
    while True:
        try:
            urllib.request.urlopen(a.llm + "/health", timeout=10).read()
            break
        except OSError:
            time.sleep(30)
    global CREDIT
    try:  # the model's name for the credits: "gemma-3-12b-it-Q4_K_M.gguf" -> "Gemma 3 12B"
        mid = json.loads(urllib.request.urlopen(a.llm + "/v1/models", timeout=10).read())["data"][0]["id"]
    except (OSError, ValueError, KeyError, IndexError):
        mid = ""
    m = re.match(r"([a-z]+)-([\d.]+)-(\d+b)", os.path.basename(mid).lower())
    model = f"{m.group(1).title()} {m.group(2)} {m.group(3).upper()}" if m else os.path.basename(mid).split(".gguf")[0]
    CREDIT = rb.machine_credit(a.llm_gpu or enh.gpu or a.gpu, "jazykový model " + model if model else "jazykový model")
    log(f"names: language model ready ({CREDIT})")
    while True:
        try:
            todo = json.loads(hub("/radio-beat/v1/server/tr", timeout=60).read())
        except (OSError, ValueError) as e:
            log(f"hub (names): {e}")
            time.sleep(10)
            continue
        if not todo:
            continue
        back = {v: k for k, v in todo.items()}
        watch, began = rb.GpuWatch(), time.monotonic()
        try:
            got = ask_llm(list(todo.values()))
        except (OSError, ValueError, KeyError) as e:
            log(f"language model: {e}")
            watch.run = False
            time.sleep(30)
            continue
        watch.run = False
        secs = (time.monotonic() - began) / len(todo)  # each name's part of the time and of what the card drew
        cost = {"s": f"{secs:.1f}"}
        if watch.watts:
            cost["wh"] = f"{secs * sum(watch.watts) / len(watch.watts) / 3600:.5f}"
        out = {back[n]: cs for n, cs in got.items() if n in back and isinstance(cs, str)}
        for k in todo:  # (a name it left out twice: needs none)
            if k not in out:
                MISSED[k] = MISSED.get(k, 0) + 1
                if MISSED[k] >= 2:
                    out[k] = ""
        try:
            hub("/radio-beat/v1/server/tr", json.dumps({"cs": out, "by": {**CREDIT, **cost}}, ensure_ascii=False).encode(),
                timeout=30).read()
        except OSError as e:
            log(f"hub (names): {e}")
        log(f"names ({cost}): " + "; ".join(f"{todo[k]} → {v or '–'}" for k, v in out.items())[:600])


pick_gpu()
threading.Thread(target=enh.maintain, daemon=True).start()
threading.Thread(target=pictures, daemon=True).start()
if a.llm:
    PROMPT = tr_prompt()
    threading.Thread(target=names, daemon=True).start()
GLib.MainLoop().run()
