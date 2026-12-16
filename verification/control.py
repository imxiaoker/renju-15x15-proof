"""Fault injection into temporary copies only, then recheck without any depth labels."""
import subprocess as sp
from pathlib import Path
root = Path("start.txt")
policy = Path("policy.raw")
before = root.read_bytes()
raw = policy.read_bytes()
rows = before.decode().splitlines()
A = list(map(int,rows[0].split()))
ix = next(i for i in range(3,len(A)) if A[i])
node = A[ix]
def reject(label, expected):
    q = sp.run(["./audit","1"],stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    if q.returncode == 0 or expected not in q.stdout:
        raise ValueError((label,q.returncode,q.stdout[-500:]))
    print("Correctly rejected",label,"->",q.stdout.strip().splitlines()[-1])
try:
    A[ix] = 0
    root.write_text(" ".join(map(str,A))+"\n"+"\n".join(rows[1:])+"\n")
    reject("one missing White 4","missing white 4")
    root.write_bytes(before)
    data=bytearray(raw)
    idx=pos=0
    target=None
    while pos<len(data):
        if idx==node: target=pos
        data[pos+1]=0
        pos+=7+5*data[pos+2]
        idx+=1
    if target is None or pos!=len(data):raise ValueError("format")
    bad=bytearray(raw)
    bad[target]=112
    policy.write_bytes(bad)
    reject("Black 5 placed on H8","collision")
    bad=bytearray(raw)
    bad[target+3:target+7]=bytes(4)
    # Redirect the selected opening to immediate victory for every actual White 6.
    for j in range(bad[target+2]):
        p=target+8+5*j
        bad[p:p+4]=bytes(4)
    policy.write_bytes(bad)
    reject("false win in 7","no guaranteed exact five")
    policy.write_bytes(data)
    q = sp.run(["./audit","3"],stdout=sp.PIPE,stderr=sp.STDOUT,text=True,check=True)
    if "max 35" not in q.stdout:raise ValueError("no bound")
    print("All",idx,"distance bytes replaced by 0, result unchanged")
    print(q.stdout[q.stdout.index("Ply 5 finished"):])
finally:
    policy.write_bytes(raw)
    root.write_bytes(before)
