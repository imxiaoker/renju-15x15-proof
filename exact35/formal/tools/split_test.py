"""Index regression tests. No download and no extraction of large raw files.

The two six-ply fixtures are checked against the separate Python replay.
The optional --h2 uses the small pre-existing complete H2 volume to check
the k=14 roots against the release index and direct-child size accounting.
"""
from __future__ import annotations
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode=True
import split_h35c as tool

ROOT = tool.ROOT
sys.path.insert(0,str(ROOT/"upstream"))
import check as oracle

DATA=ROOT/"formal"/"data"
COLS="begin end k B W effective_bytes raw_bytes nodes children root_begin".split()


def check(ok,message):
    if not ok:
        raise AssertionError(message)


def parse(data):
    table=csv.DictReader(io.StringIO(data.decode("ascii")),delimiter="\t")
    check(table.fieldnames==COLS,table.fieldnames)
    return [tuple(int(row[k],0) for k in COLS) for row in table]


def invoke(data,*args,reject=False):
    p=subprocess.run([tool.EXE,*map(str,args)],input=data,capture_output=True,timeout=30)
    if reject:
        check(p.returncode!=0 and p.stderr.startswith(b"REJECT "),p.stderr)
        return []
    check(p.returncode==0 and p.stderr.startswith(b"PASS "),p.stderr)
    return parse(p.stdout)


class Observe(oracle.Verify):
    def __init__(self,data):
        super().__init__(data)
        self.candidates=[]

    def response(self,B,W,P,Q,k,rank,regular=False):
        at,nodes=self.cursor,self.nodes
        result=super().response(B,W,P,Q,k,rank,regular)
        if result is not None and not rank and k>=5:
            self.candidates.append((at+1,self.cursor,k-1,B,W | (1<<self.data[at]),
                                    self.nodes-nodes))
        return result

    def reference(self):
        head=self.data.split(b"\n",1)[0]
        fields=head.split()
        moves=list(map(int,fields[3:]))
        check(len(moves)==6,fields)
        B=sum(1<<i for i in moves[::2])
        W=sum(1<<i for i in moves[1::2])
        self.run()
        self.candidates.append((0,self.cursor,14,B,W,self.nodes))
        return len(head)+1


def expected(candidates,base,threshold):
    # A list of disjoint still-visible intervals is sufficient for tiny fixtures.
    rows,stack=[],[]
    for lo,hi,k,b,w,nodes in candidates:
        j=len(stack)
        while j>0 and stack[j-1][0]>=lo:
            j-=1
        direct=stack[j:]
        check(all(stop<=hi and d<k for start,stop,d in direct),"crossing sibling")
        size=hi-lo-sum(stop-start-1 for start,stop,_ in direct)
        if k==14 or size>=threshold:
            rows.append((base+lo,base+hi,k,b,w,size,hi-lo,nodes,len(direct),base))
            stack[j:]=[(lo,hi,k)]
    return rows


def fixture(label):
    data=(DATA/(label+".h35c")).read_bytes()
    v=Observe(data)
    origin=v.reference()
    tests={}
    for threshold in [1,257,4096,1<<20]:
        rows=invoke(data,"--threshold",threshold)
        want=expected(v.candidates,origin,threshold)
        check(rows==want,(label,threshold,len(rows),len(want)))
        tests[str(threshold)]=len(rows)
    check(invoke(data)==expected(v.candidates,origin,1<<20),"default threshold")
    base=10_000_000_001
    check(invoke(data,"--base",base,"--threshold",4096)
          ==expected(v.candidates,base,4096),"64-bit offsets")
    # Reorient the six header points by 180 degrees and prepend the inverse
    # wrapper. The root is rotated, its descendants must regain the original
    # orientation. The nested read of the same k may not produce a second cut.
    head,payload=data.split(b"\n",1)
    fields=head.split()
    rotated=b" ".join(fields[:3]+[str(224-int(x)).encode() for x in fields[3:]])
    wrapped=rotated+b"\n"+bytes([250,3])+payload
    w=Observe(wrapped)
    new_origin=w.reference()
    cuts=invoke(wrapped,"--threshold",257)
    check(cuts==expected(w.candidates,new_origin,257),"rotated wrapper")
    check(w.rotations==v.rotations+1,"orientation counter")
    check(len(cuts)==tests["257"] and sum(x[2]==14 for x in cuts)==1,"duplicate wrapper")
    invoke(data[:-1],reject=True)
    invoke(data+b"\x00",reject=True)
    invoke(data,"--threshold",0,reject=True)
    invoke(data,"--base",2**64-1,reject=True)
    return dict(nodes=v.nodes,positions=len(v.candidates),rotations=v.rotations,
                emitted=tests,rotated_wrapper_rows=len(cuts),invalid_inputs_rejected=4)


def check_h2():
    manifest=json.loads((DATA/"manifest.json").read_bytes())
    part=next(x for x in manifest["parts"] if x["history"].split()[2]=="H2")
    check(len(part["volumes"])==1,"expected a single H2 volume")
    vol=part["volumes"][0]
    path=ROOT/"cache"/vol["name"]
    check(path.name=="h9-b33-h2-001-202665196446e7b0.xz" and not path.is_symlink(),path)
    with path.open("rb") as src:
        check(hashlib.file_digest(src,"sha256").hexdigest()==vol["sha256"],"H2 volume digest")
    proc=subprocess.run([sys.executable,str(Path(tool.__file__)),"index",str(path)],
                        capture_output=True,timeout=180)
    check(proc.returncode==0 and proc.stderr.startswith(b"PASS "),proc.stderr)
    rows=parse(proc.stdout)
    with (DATA/"white-six.csv").open(encoding="utf-8-sig",newline="") as src:
        gold=[x for x in csv.DictReader(src) if x["black3"]=="H2"]
    check(len(gold)==221,"reference count")
    roots=0
    stack=[]
    for lo,hi,k,b,w,effective,raw,nodes,children,root in rows:
        check(root<=lo<=hi<=part["raw_size"] and hi-lo==raw,(lo,hi,k))
        check(4<=k<=14 and (k==14 or effective>=tool.DEFAULT_THRESHOLD),k)
        check(b.bit_count()==w.bit_count()==17-k and b&w==0 and (b|w)<1<<225,(b,w))
        check(children<=len(stack),"too many children")
        direct=stack[len(stack)-children:]
        check(all(lo<start<end<=hi and level<k and parent==root
                  for start,end,level,parent in direct),"bad cut nesting")
        check(all(a[1]<=b[0] for a,b in zip(direct,direct[1:])),"sibling overlap")
        check(raw-sum(y-x-1 for x,y,_,_ in direct)==effective,"effective bytes")
        stack[len(stack)-children:]=[(lo,hi,k,root)]
        if k==14:
            ref=gold[roots]
            B=sum(1<<oracle.xy(x) for x in ["H8",ref["black3"],ref["black5"]])
            W=sum(1<<oracle.xy(x) for x in ["H9",ref["white4"],ref["white6"]])
            check((lo,hi,b,w,nodes)==(int(ref["begin"]),int(ref["end"]),B,W,int(ref["nodes"])),ref)
            check(len(stack)==1 and lo==root,"root accounting")
            stack.clear()
            roots+=1
    check(not stack and roots==221,"missing six-ply roots")
    check(sum(x[7] for x in rows if x[2]==14)+1==part["verified_nodes"],"node count")
    check(sum(x[5]-x[8] for x in rows)==sum(int(x["end"])-int(x["begin"]) for x in gold),
          "byte accounting")
    (ROOT/"run"/"split_H2.tsv").write_bytes(proc.stdout)
    return dict(roots=roots,rows=len(rows),max_effective=max(x[5] for x in rows),
                output_bytes=len(proc.stdout),pass_line=proc.stderr.decode().strip())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--h2",action="store_true")
    args=parser.parse_args()
    check(hashlib.sha256(tool.SOURCE.read_bytes()).hexdigest()==tool.PIN,"source changed")
    results={label:fixture(label) for label in ["K15-I6","N9-N6"]}
    if args.h2:
        results["H2"]=check_h2()
    results["upstream_sha256"]=hashlib.sha256(tool.SOURCE.read_bytes()).hexdigest()
    text=json.dumps(results,indent=2)
    (ROOT/"run"/"split_tests.json").write_text(text+"\n",encoding="utf-8")
    print(text)


if __name__=="__main__":
    main()
