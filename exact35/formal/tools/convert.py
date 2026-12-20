"""Generate untrusted White move advice for two full-depth examples.
All occupancy, win, foul and coverage checks are redone in Lean on actual boards.
The converter fails if a marker outside the supported subset is seen.
"""
from pathlib import Path
import hashlib, sys
from collections import Counter
here=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(here.parent/'upstream'))
import check as c

cases={
    "K15-I6":("26b759af7eb7d0222bf5f210931626b170647e6e02a0249ba5372775383bed44","H8 H9 K15 I9 I6 G9",13209),
    "N9-N6":("ed322122db59322b7c7da27761aa888744877abec210158edcc912c98979b6be","H8 H9 N9 G9 N6 I9",105342)
}
mapping=list(range(225))
store=bytearray()
offsets={}
def put(entry):
    entry=bytes(entry)
    if entry not in offsets:
        offsets[entry]=len(store)
        store.extend(entry)
    return offsets[entry]
def reply(w,n):
    return bytes([mapping[w] if w<225 else w])+n.to_bytes(4,'little')
foul=reply(254,0)
block=reply(253,0)
pair=put([0])
def full(actions,free):
    # At points not vacant even on the base board the value is immaterial.
    # The Lean reader rechecks every actual move, including default responses.
    entries=[(mapping[b],actions.get(b,foul)) for b in c.bits(free)]
    common=Counter(t for _,t in entries).most_common(1)[0][0]
    diff=sorted((b,item) for b,item in entries if item!=common)
    if len(diff)>180:
        values=dict(entries)
        return put(b'\x03'+b''.join(values.get(b,foul) for b in range(225)))
    assert len({b for b,_ in diff})==len(diff)
    return put(b'\x04'+common+bytes([len(diff)])+b''.join(bytes([b])+t for b,t in diff))
def double(mask):
    u,v=list(c.bits(mask))[:2]
    return put([1,mapping[u],mapping[v]])
def win2(B,W,Q):
    dest={}
    for i in c.bits(Q[3]):
        gaps=c.interval[i][0]&~W
        for w in c.bits(gaps):
            dest[w]=dest.get(w,0)|(gaps^(1<<w))
    return [(w,m) for w,m in dest.items() if m.bit_count()>=2]
class Export(c.Verify):
    def __init__(self,blob):
        super().__init__(blob)
        self.stack=[]
    def response(self,B,W,P,Q,k,rank,regular=False):
        w=self.data[self.cursor]
        original=self.stack[-1]
        r=super().response(B,W,P,Q,k,rank,regular)
        if r is None:return None
        edge=reply(w,self.last)
        if regular:
            original['default']=(edge,r[0])
        else:
            b=(original['B']^B).bit_length()-1
            assert B==(original['B']|1<<b) and b not in original['moves']
            original['moves'][b]=edge
        return r
    def check(self,B,W,P,Q,k,rank):
        pos=self.cursor
        tag=self.data[pos] if len(self.data)>pos else -1
        free=c.ALL&~(B|W)
        win=c.cover(Q[4])&free
        if tag==250 and self.modern and k>=4 and rank==0 and win.bit_count()<2:
            # check.Verify reorients the child. Undo its coordinate change
            # when encoding each reply for the original, physical position.
            t=self.data[pos+1]
            previous=mapping.copy()
            try:
                for cell in range(225):mapping[c.symmetry(cell,t)]=previous[cell]
                return super().check(B,W,P,Q,k,rank)
            finally:
                mapping[:]=previous
        f={'B':B,'moves':{}}
        self.stack.append(f)
        r=super().check(B,W,P,Q,k,rank)
        self.stack.pop()
        moves=f['moves']
        if k==1:
            addr=pair
        elif win.bit_count()>1:
            addr=double(win)
        elif win:
            b=win.bit_length()-1
            edge=block if tag==251 and k==2 else moves.get(b,foul)
            addr=put(bytes([2,mapping[b]])+edge)
        elif k==2 and not c.open4(P[3],B,W):
            addr=pair
        elif tag==253 and k==3 and rank==0:
            stops=c.three_safe(P,B,W,True)
            assert isinstance(stops,dict)
            for b in c.bits(free):
                allowed=stops.get(b,free)&free&~(1<<b)
                assert allowed
                moves[b]=reply(allowed.bit_length()-1,pair)
            addr=full(moves,free)
        elif tag==252 and 3<=k<=5:
            targets=win2(B,W,Q)
            special=c.defenses(P,Q,B,W,rank,[0]*4)
            for b in c.bits(free&~special):
                w,m=next((w,m&~(1<<b)) for w,m in targets if w!=b and (m&~(1<<b)).bit_count()>=2)
                moves[b]=reply(w,double(m))
            addr=full(moves,free)
        elif 'default' in f:
            default,protected=f['default']
            for b in c.bits(free&~protected):
                assert b not in moves
                moves[b]=default
            addr=full(moves,free)
        elif tag==255:
            addr=full(moves,free)
        else:
            raise ValueError(('unsupported advice',tag,k,rank))
        self.last=addr
        return r
def encode(raw,history,nodes,mirror=False):
    global pair
    store.clear()
    offsets.clear()
    mapping[:]=[c.symmetry(i,int(mirror)) for i in range(225)]
    pair=put([0])
    v=Export(raw)
    assert v.run()==(history,33) and v.nodes==nodes
    # The last four bytes hold the root offset in bytes.
    assert len(store)<1<<32
    return bytes(store)+v.last.to_bytes(4,'little')

def single(case):
    sha,history,nodes=cases[case]
    raw=(here/f'data/{case}.h35c').read_bytes()
    assert hashlib.sha256(raw).hexdigest()==sha
    data=encode(raw,history,nodes)
    (here/f'data/{case}.bin').write_bytes(data)
    print('nodes',nodes,'distinct records',len(offsets),'bytes',len(data),'SHA256',hashlib.sha256(data).hexdigest())

if __name__=='__main__':
    single(sys.argv[1] if len(sys.argv)>1 else "K15-I6")
