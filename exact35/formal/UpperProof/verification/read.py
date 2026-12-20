"""Unpack the public strategy as data only. No project modules or JavaScript."""
from pathlib import Path
import sys, gzip, hashlib, json, csv, re, struct
from collections import Counter
base = Path(sys.argv[1]) / 'docs'
text = (base / 'index.html').read_text(encoding='utf-8')
meta = json.loads(re.search(r'<script type="application/json" id="config">(.*?)</script>',text,re.S)[1])
packed = (base / 'strategy.h8').read_bytes()
raw = gzip.decompress(packed)
def require(v):
    if not v: raise ValueError("invalid input")
print('strategy.h8 SHA256', hashlib.sha256(packed).hexdigest())
print('decompressed SHA256', hashlib.sha256(raw).hexdigest())
require(hashlib.sha256(raw).hexdigest()==meta['digest'])
def orbit(p):
    return tuple(sorted([abs(p%15-7), abs(p//15-7)]))
groups = Counter(orbit(p) for p in range(225) if p!=112)
seen = set()
with open('start.txt','w') as f:
    for r, routes in meta['first'].items():
        w=int(r)
        require(0<=w<225 and orbit(w) in groups and orbit(w) not in seen)
        seen.add(orbit(w))
        # Infer Black 3 from the third unused cell in this 225-entry table.
        empty={i for i,k in enumerate(routes) if k==0}
        require(len(routes)==225 and len(empty)==3 and {112,w} <= empty)
        b, = empty - {112,w}
        require(all(type(k)==int and 0<=k<meta['count'] for k in routes))
        print(w,b,groups[orbit(w)],*routes,file=f)
require(len(seen)==35 and seen==set(groups))
print('White 2 orbits',len(seen), 'points',sum(groups.values()))
Path('policy.raw').write_bytes(raw)
