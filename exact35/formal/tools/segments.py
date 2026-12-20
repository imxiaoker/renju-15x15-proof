"""Build independently checkable pieces of a 4-ply or 6-ply H35c stream.
A source-emitted cut must point to an actual proof of the same position.
"""
from dataclasses import dataclass
import csv, io, sys, subprocess, hashlib, os, json
from pathlib import Path
from raw_build import root,formal,write,digest

@dataclass(slots=True)
class Node:
    start:int
    stop:int
    goal:tuple
    children:list
    size:int
    nodes:int
    root:int

    @property
    def cost(self):
        return self.nodes-sum(c.nodes for c in self.children)

    def piece(self,raw,base=0):
        cursor=self.start
        blocks=[]
        for ch in self.children:
            assert self.start<=cursor<=ch.start<ch.stop<=self.stop
            blocks.append(raw[cursor-base:ch.start-base])
            blocks.append(b'\xf7')
            cursor=ch.stop
        blocks.append(raw[cursor-base:self.stop-base])
        value=b''.join(blocks)
        assert len(value)==self.size
        return value

def iter_nodes(stream):
    frontier=[]
    for line in csv.DictReader(stream,delimiter='\t'):
        i,j,k,B,W,c,rawsize,count,ways,start=(int(line[k],0) for k in (
              'begin','end','k','B','W','effective_bytes','raw_bytes','nodes','children','root_begin'))
        assert 4<=k<=14 and 0<=start<=i<=j and j-i==rawsize
        assert len(frontier)>=ways
        children=frontier[-ways:] if ways else []
        if ways:del frontier[-ways:]
        assert all(x.goal[0]<k and x.root==start for x in children)
        assert c==rawsize-sum(x.stop-x.start-1 for x in children)
        assert count>sum(x.nodes for x in children)
        node=Node(i,j,(k,B,W),children,c,count,start)
        yield node
        if k==14:
            assert i==start and not frontier
        else:frontier.append(node)
    assert not frontier
def parse(tsv):
    return list(iter_nodes(io.StringIO(tsv)))

def goal(q):return f"({q[0]},0x{q[1]:x},0x{q[2]:x})"

def pack(pairs):
    jobs=[]
    blob=bytearray()
    for x,value in pairs:
        assert len(value)==x.size
        c=len(blob)
        blob.extend(value)
        deps=','.join(goal(child.goal) for child in x.children)
        jobs.append(f"  ⟨{goal(x.goal)},[{deps}],{c},{len(blob)}⟩")
    return ',\n'.join(jobs),bytes(blob)

def smoke():
    original=formal/'data/N9-N6.h35c'
    raw=original.read_bytes()
    p=subprocess.run([str(root/'run/split_h35c.exe'),'--threshold','4096'],input=raw,
        capture_output=True,check=True)
    nodes=parse(p.stdout.decode('ascii'))
    assert len(nodes)==14 and nodes[-1].goal[0]==14
    jobs,blob=pack([(x,x.piece(raw)) for x in nodes])
    assert sum(x.cost for x in nodes)==105342
    write(formal/'data/N9-segmented.bin',blob)
    target=formal/'Lower/SegmentedExample.lean'
    script=f"""import Lower.Parts

namespace Renju.Lower.SegmentedExample
set_option maxHeartbeats 0
def jobs : List Parts.Job := [
{jobs}]
def data : ByteArray := book% "data/N9-segmented.bin"

theorem segments : Parts.Checked jobs :=
  Parts.byData (data := data) (by native_decide)

theorem through33 : Holds 14 (B6 103 148) (W6 103 148) :=
  Parts.rows (keys := [(103,148)]) segments (by native_decide) (by native_decide)
    (103,148) (by simp)

-- All direct dependencies of the root must be addressed.
example : Parts.closed [jobs.getLast! (by decide)] = false := by native_decide
example : Parts.closed (jobs.drop 1) = false := by native_decide
example : (jobs.drop (jobs.length - 1)).all
    (fun j => Leaves.check data [] j.goal j.first j.stop) = false := by native_decide
example : Parts.covers jobs [(103,149)] = false := by native_decide
end Renju.Lower.SegmentedExample
""".replace("[jobs.getLast! (by decide)]","(jobs.drop (jobs.length - 1))")
    write(target,script)
    print("cut rows",len(nodes),"new length",len(blob),"raw payload",nodes[-1].stop-nodes[-1].start)

if __name__=='__main__':smoke()
