"""Run the independent directional tests and check in-memory mutations."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def run(*cmd):
    subprocess.run(cmd, check=True, cwd=ROOT)


def main():
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    lib = ROOT / ".lake/build/lib"
    if sys.platform == "win32":
        files = lib / "renju35_Renju.dll", lib / "lean/renju35_Cases_Backend.dll"
    elif sys.platform == "darwin":
        files = lib / "librenju35_Renju.dylib", lib / "lean/librenju35_Cases_Backend.dylib"
    else:
        files = lib / "librenju35_Renju.so", lib / "lean/librenju35_Cases_Backend.so"
    flags = ["--plugin=" + str(p) for p in files] if all(p.is_file() for p in files) else []
    with TemporaryDirectory() as d:
        inp = Path(d) / "rules.txt"
        run(sys.executable, "-B", "tests/rules.py", "--output", inp)
        run("lake", "env", "lean", *flags, "--run", "tests/Rules.lean", inp)
        run("lake", "env", "lean", *flags, "--run", "tests/Reject.lean")
    print("PASS independent referee and rejection tests")


if __name__ == "__main__":
    main()
