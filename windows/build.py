"""Packs Rádio Beat for Windows (the Vojta / Adalbert troglodyte edition): run with MSYS2's UCRT64 Python after
`pacman -S` of the packages in .github/workflows/windows.yml. Makes dist/RadioBeat/:

  runtime/  Python, GTK 4, libadwaita, PyGObject, pycairo, mpv and ffmpeg (the AI pictures' steps) from MSYS2
  app/      the app's own files and VERSION (the commit), which the app replaces itself when it updates

windows/installer.iss then turns it into one setup .exe (installed per user, no administrator needed).
"""
import os
import shutil
import subprocess
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PREFIX = sys.prefix  # C:/msys64/ucrt64
OUT = os.path.join(REPO, "dist", "RadioBeat")
RT = os.path.join(OUT, "runtime")
PY = f"python{sys.version_info.major}.{sys.version_info.minor}"

APP_FILES = ["radio_beat.py", "titles_cs.json", "titles_who.json", "days_cz.json", "logo-hd.png", "LICENSE", "README.md", "CHANGELOG.md"]
APP_DIRS = ["fonts", "appicon", "certs"]
EXES = ["python.exe", "pythonw.exe", f"{PY}.exe", "mpv.exe", "ffmpeg.exe", "gdbus.exe", "gspawn-win64-helper.exe",
        "gspawn-win64-helper-console.exe"]
# what's not needed of Python's own library
PY_SKIP = {"test", "idlelib", "tkinter", "turtledemo", "ensurepip", "lib2to3", "unittest", "pydoc_data",
           "venv", "distutils"}


def copy(src: str, dst: str) -> None:
    if os.path.isdir(src):
        shutil.copytree(src, dst, dirs_exist_ok=True, ignore=shutil.ignore_patterns("__pycache__", "*.a"))
    elif os.path.exists(src):
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy2(src, dst)


def dll_deps(files: list) -> set:
    """Every DLL from PREFIX/bin the files load, directly or not (ntldd -R)."""
    need, todo = set(), list(files)
    bindir = os.path.normcase(os.path.join(PREFIX, "bin"))
    while todo:
        out = subprocess.run(["ntldd", "-R", *todo[:40]], capture_output=True, text=True).stdout
        todo = todo[40:]
        for line in out.splitlines():
            if "=>" not in line:
                continue
            path = line.split("=>", 1)[1].strip().split(" (0x")[0].strip()
            if os.path.normcase(os.path.dirname(path)) == bindir and path not in need:
                need.add(path)
    return need


def main() -> None:
    shutil.rmtree(OUT, ignore_errors=True)
    bin_out = os.path.join(RT, "bin")
    os.makedirs(bin_out)
    for exe in EXES:
        copy(os.path.join(PREFIX, "bin", exe), os.path.join(bin_out, exe))
    # Python's library, the bindings (gi, cairo) in site-packages
    lib = os.path.join(PREFIX, "lib", PY)
    for name in os.listdir(lib):
        if name in PY_SKIP or name == "site-packages":
            continue
        copy(os.path.join(lib, name), os.path.join(RT, "lib", PY, name))
    site = os.path.join(lib, "site-packages")
    for name in os.listdir(site):
        if name.split(".")[0].split("-")[0] in ("gi", "cairo", "pycairo", "PyGObject"):
            copy(os.path.join(site, name), os.path.join(RT, "lib", PY, "site-packages", name))
    # GTK's data: type libraries, settings schemas, icons, image loaders, GIO modules, translations
    for rel in ("lib/girepository-1.0", "lib/gdk-pixbuf-2.0", "lib/gio/modules", "share/glib-2.0/schemas",
                "share/icons/Adwaita", "share/icons/hicolor", "etc/fonts", "share/fontconfig", "share/gtk-4.0",
                "share/locale/cs", "share/locale/sk", "ssl", "etc/ssl"):
        copy(os.path.join(PREFIX, *rel.split("/")), os.path.join(RT, *rel.split("/")))
    # the DLLs all of that loads
    seeds = [os.path.join(PREFIX, "bin", e) for e in EXES if os.path.exists(os.path.join(PREFIX, "bin", e))]
    for root, _dirs, files in os.walk(RT):
        seeds += [os.path.join(root, f) for f in files if f.endswith((".pyd", ".dll"))]
    for name in ("libgtk-4-1.dll", "libadwaita-1-0.dll", "libgirepository-2.0-0.dll", "libgirepository-1.0-1.dll",
                 "libpangocairo-1.0-0.dll", "libpangowin32-1.0-0.dll", "libpangoft2-1.0-0.dll", "librsvg-2-2.dll",
                 "libgraphene-1.0-0.dll", "libgdk_pixbuf-2.0-0.dll", "libharfbuzz-0.dll", "libepoxy-0.dll",
                 "libcairo-gobject-2.dll"):
        p = os.path.join(PREFIX, "bin", name)
        if os.path.exists(p):
            seeds.append(p)
    for dll in sorted(dll_deps(seeds) | {s for s in seeds if os.path.dirname(s) == os.path.join(PREFIX, "bin")}):
        copy(dll, os.path.join(bin_out, os.path.basename(dll)))
    # the app
    app = os.path.join(OUT, "app")
    for f in APP_FILES:
        copy(os.path.join(REPO, f), os.path.join(app, f))
    for d in APP_DIRS:
        copy(os.path.join(REPO, d), os.path.join(app, d))
    sha = os.environ.get("GITHUB_SHA") or subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO,
                                                         capture_output=True, text=True).stdout.strip()
    with open(os.path.join(app, "VERSION"), "w") as f:
        f.write(sha + "\n")
    size = sum(os.path.getsize(os.path.join(r, f)) for r, _d, fs in os.walk(OUT) for f in fs)
    print(f"dist/RadioBeat: {size / 1e6:.0f} MB, {len(os.listdir(bin_out))} files in runtime/bin")


if __name__ == "__main__":
    main()
