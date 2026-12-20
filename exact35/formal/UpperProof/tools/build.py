"""Rebuild the proof with a bounded number of concurrent case compilations."""
from __future__ import annotations
import argparse
import csv
import ctypes
from datetime import datetime
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parents[1]

def available_commit_mib() -> int:
    if os.name != "nt":
        return 10**9
    class Status(ctypes.Structure):
        _fields_ = [("length",ctypes.c_ulong),("load",ctypes.c_ulong)] + [
            (n,ctypes.c_uint64) for n in "total free pages avail vs va ex".split()]
    stats=Status()
    stats.length=ctypes.sizeof(stats)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stats)):
        raise ctypes.WinError()
    return stats.avail//1048576

def stamp():
    return datetime.now().isoformat(timespec="seconds")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("-j", type=int, default=4, help="maximum parallel case builds")
    ap.add_argument("--group", type=int, default=2, help="maximum cases per Lake invocation")
    ap.add_argument("--cases-only",action="store_true")
    ap.add_argument("--windows-reserve-mib", type=int, default=4000)
    ap.add_argument("--logs",default="build-logs")
    opt=ap.parse_args()
    if min(opt.j,opt.group)<1:
        ap.error("need positive sizes")
    if opt.windows_reserve_mib < 0:
        ap.error("negative reserve")
    os.chdir(BASE)
    os.environ["LEAN_NUM_THREADS"]=str(min(opt.j,2))
    out=Path(opt.logs)
    out.mkdir(exist_ok=True,parents=True)
    lake=shutil.which("lake")
    if not lake:
        raise SystemExit("lake missing from PATH")
    def run(*args):
        subprocess.run(args,check=True)
    run(sys.executable, "-B", "tools/source_audit.py")
    run(sys.executable, "-B", "tools/audit_books.py")
    run(sys.executable, "-B", "tools/generate_cases.py","--check")
    run(lake,"build","Renju:shared","Cases.Backend:dynlib","Upper.Entry","Upper.Strategy")
    with open("data/forecast.csv",encoding="utf-8") as f:
        forecast={r["class"]:int(r["visits_all"]) for r in csv.DictReader(f) if r["class"]!="total"}
    if len(forecast)!=35:
        raise ValueError("bad worklist")
    todo=sorted(forecast,key=forecast.get)
    running={}
    failed=[]
    runenv=os.environ.copy()
    with (out/"runs.tsv").open("w",encoding="utf-8",newline="") as index:
        writer=csv.writer(index,delimiter="\t")
        writer.writerow(["started","ended","exit","seconds","cases","file"])
        while todo or running:
            for p in list(running):
                rc=p.poll()
                if rc is None:continue
                names,started,at,path,fp=running.pop(p)
                fp.close()
                writer.writerow([started,stamp(),rc,round(time.monotonic()-at,2),",".join(names),path.name])
                index.flush()
                print(stamp(),"end",names,"exit",rc,flush=True)
                if rc:failed.extend(names)
            capacity=opt.j-sum(len(v[0]) for v in running.values())
            mib=available_commit_mib()
            # Leave space for the host and for Lake itself. With several
            # waiting jobs prefer pairs to reduce Lake's per-process overhead.
            slots=(mib-opt.windows_reserve_mib-1050)//1280
            n=min(opt.group,capacity,len(todo),slots)
            if todo and not running and n < 1:
                raise SystemExit(f"Windows commit limit: {mib} MiB free, "
                    f"{opt.windows_reserve_mib + 2330} requested. "
                    "Free memory or change --windows-reserve-mib and restart to resume.")
            if n>0 and (n>=2 or len(todo)==1 or opt.j==1 or opt.group==1 or not running):
                names=[todo.pop() for _ in range(n)]
                path=out/("build-"+"-".join(names)+".log")
                fp=path.open("wb")
                runenv["LEAN_NUM_THREADS"]=str(n)
                proc=subprocess.Popen([lake,"build",*("Cases."+w for w in names)],stdout=fp,stderr=subprocess.STDOUT,
                    env=runenv,creationflags=getattr(subprocess,"BELOW_NORMAL_PRIORITY_CLASS",0))
                running[proc]=(names,stamp(),time.monotonic(),path,fp)
                print(stamp(),"start",names,"pid",proc.pid,"free commit MiB",mib,flush=True)
                try:
                    proc.wait(timeout=6)
                except subprocess.TimeoutExpired:
                    pass
                continue
            if todo or running:time.sleep(2)
    if failed:
        raise SystemExit("Failed: "+str(failed)+". See "+str(out))
    if not opt.cases_only:
        os.environ["LEAN_NUM_THREADS"]=str(min(opt.j,4))
        run(lake,"build","Upper")
        run(lake,"env","lean","Audit.lean")
        run(lake,"env","leanchecker","--fresh","-v","Upper")
        print("PASS fresh kernel replay (native results treated as axioms)",flush=True)
        run(sys.executable, "-B", "tools/regress.py")
    print(stamp(),"finished",flush=True)
if __name__=="__main__":
    main()
