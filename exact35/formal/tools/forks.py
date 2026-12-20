"""Supply up to two White fork hints per six-ply position.
Neither these patterns nor the generator are trusted by the Lean proof."""
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parents[1]/"data"
w4=(root/'W4.bin').read_bytes()
w6=(root/'W6.bin').read_bytes()
def lines():
    for dx,dy in ((1,0),(0,1),(-1,1),(1,1)):
        for j in range(-4,1):
            points={(7+(j+k)*dx,6+(j+k)*dy) for k in range(5)}
            if all(0<=x<15 and 0<=y<15 for x,y in points):
                yield {x+15*y for x,y in points}
spans=list(lines())
data=bytearray([255])*(6*225*225)
count=Counter()
for key,f in enumerate(w6):
    if f>=225:continue
    b,e=divmod(key,225)
    B={112,b,e}
    W={97,w4[b],f}
    moves={}
    for line in spans:
        if not W.issubset(line) or line&B:continue
        a,z=sorted(line-W)
        moves.setdefault(a,set()).add(z)
        moves.setdefault(z,set()).add(a)
    forks=[(w,*sorted(ends)[:2]) for w,ends in sorted(moves.items()) if len(ends)>=2]
    count[len(forks)]+=1
    for i,fork in enumerate(forks[:2]):
        j=6*key+3*i
        data[j:j+3]=bytes(fork)
assert sum(count.values())==49283
(root/'forks.bin').write_bytes(data)
print(sorted(count.items()))
