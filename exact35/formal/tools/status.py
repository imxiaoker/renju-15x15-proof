"""Offline inventory. A replay record is not a Lean proof."""
from pathlib import Path
import hashlib,csv,json
here=Path(__file__).resolve().parents[1]
root=here.parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pins=json.loads((root/'run/pins.json').read_bytes())
assert pins['commit']=='35d8663935fb2906284708faebc438ab7c295869'
for item in pins['files']:
    p=root/'upstream'/item['path']
    raw=p.read_bytes()
    assert len(raw)==item['size']
    assert hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()==item['sha'],p
    if item['path'].startswith('data/'):
        assert (here/item['path']).read_bytes()==raw
base=here/'UpperProof'
upper=(base/'SOURCE-SHA256SUMS').read_text(encoding='utf8').splitlines()
for l in upper:
    sha,path=l.split(maxsplit=1)
    assert digest(base/path)==sha,path
print('Pinned inputs',len(pins['files']),'upper files',len(upper))
m=json.loads((here/'data/manifest.json').read_bytes())
r=json.loads((here/'data/replay.json').read_bytes())
published={a['history']:a for a in r['parts']}
log={}
for p in (root/'run/progress').glob('*.json'):
    a=json.loads(p.read_bytes())
    record=a['record']
    key=record['history']
    assert key not in log
    assert {k:v for k,v in record.items() if k!='six'}==published[key]
    if (root/'run/replay.exe').exists():assert digest(root/'run/replay.exe')==a['checker']
    assert len(record["six"])==221
    log[key]=record['verified_nodes']
print('Native records matching published counters:',len(log),'of',len(m['parts']),'nodes',sum(log.values()),'of',m['nodes'])
vols=[v for q in m['parts'] for v in q['volumes']]
ok=[]
for v in vols:
    p=root/'cache'/v['name']
    if not p.exists():continue
    assert p.stat().st_size==v['size'] and digest(p)==v['sha256'],p
    ok.append(v['size'])
print('XZ present and verified',len(ok),'of',len(vols),'bytes',sum(ok))
rows=list(csv.DictReader((here/'data/white-six.csv').open(encoding='utf-8-sig')))
sizes=sorted(int(r['nodes']) for r in rows)
print('Stored ply-six subtrees',len(rows),'sum plus roots',sum(sizes)+len(m['parts']))
print('Minimum, two middle values, maximum:',sizes[0],*sizes[len(rows)//2-1:len(rows)//2+1],sizes[-1])
print('Largest ten share %.3f%%'%(100*sum(sizes[-10:])/m['nodes']))
for f in ('K15-I6','N9-N6'):
    for ext in ('.h35c','.bin'):
        p=here/'data'/(f+ext)
        print(f+ext,p.stat().st_size,digest(p))
batch=here/'data/batch'
meta=json.loads((batch/'index.json').read_bytes())
actual=json.loads((batch/'entries.json').read_bytes())
w4=(here/'data/W4.bin').read_bytes()
w6=(here/'data/W6.bin').read_bytes()
def flip(p):return 15*(p//15)+14-(p%15)
def label(p):return chr(ord('A')+p%15)+str(15-p//15)
real={}
by_key={r["black3"]+'-'+r["black5"]:r for r in rows}
for item in meta:
    key=item['key']
    source=by_key[key]
    p=batch/(key+'.h35c')
    assert digest(p)==item["sha"]
    header,data=p.read_bytes().split(b'\n',1)
    pos=list(map(int,header.split()[3:]))
    assert header.split()[:3]==[b'H35c',b'33',b'6'] and pos==item["plies"]
    assert item['nodes']==int(source['nodes'])
    assert len(data)==int(source['end'])-int(source['begin'])
    assert list(map(label,pos[2:]))==[source[s] for s in ('black3','white4','black5','white6')]
    assert pos[:2]==[112,97]
    for mir in range(1 if flip(pos[2])==pos[2] else 2):
        b,w,e,f=[flip(i) if mir else i for i in pos[2:]]
        assert w4[b]==w and w6[b*225+e]==f and (b,e) not in real
        real[(b,e)]=key+('-m' if mir else '')+'.bin'
assert len(actual)==len(real)==len({(r['b'],r['e']) for r in actual})
for r in actual:
    p=batch/r['path']
    assert real[r['b'],r['e']]==r['path'] and p.stat().st_size==r['size'] and digest(p)==r['sha']
assert (10,143) in real and (103,148) not in real
print('Batch inputs and orientation maps agree',len(meta),'stored /',len(real),'actual')
print('With N9-N6:',len(meta)+1,'stored /',len(real)+1,'actual. Uncovered',49283-len(real)-1)
