"""Offline verifier. Requires Python 3.10+ and a C++17 compiler with GNU libstdc++."""
import argparse, hashlib, os, subprocess as sp, sys, tempfile
from pathlib import Path
base=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument("--controls",action="store_true",help="also try three corrupted copies and erased depth labels")
ap.add_argument("-j",type=int,default=3,choices=range(1,9))
args=ap.parse_args()
def main():
    for line in (base/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        sha,name=line.split("  ",1)
        f=base/name
        if base not in f.resolve().parents or hashlib.sha256(f.read_bytes()).hexdigest()!=sha:
            raise SystemExit("File check failed: "+name)
    print("Package integrity OK",flush=True)
    if os.name=="posix":
        import resource
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with tempfile.TemporaryDirectory(prefix="renju35-") as d:
        exe=Path(d)/("audit.exe" if os.name=="nt" else "audit")
        def run(*cmd):
            sp.run(cmd,cwd=d,check=True)
        run(sys.executable,"-B",base/"read.py",base)
        run(os.environ.get("CXX","g++"),"-std=c++17","-O3","-pthread",base/"audit.cpp","-o",exe)
        run(exe,str(args.j))
        if args.controls:
            run(sys.executable,"-B",base/"control.py")
if __name__=="__main__":main()
