"""Read the pinned v1 header and ply-6 index. Byte tables are untrusted input."""
from pathlib import Path
import csv, hashlib, json
root=Path(__file__).resolve().parents[1]
src=root/'data'
def point(t):
    i=ord(t[0])-65+15*(15-int(t[1:]))
    assert 0<=i<225 and cell(i)==t
    return i
def cell(i):
    return chr(65+i%15)+str(15-i//15)
def flip(i):
    return 15*(i//15)+14-(i%15)
def read(name):
    with (src/name).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))
blob=(src/'manifest.json').read_bytes()
assert hashlib.sha256(blob).hexdigest()=='8666c72648cd5b2915e1143a21fb95bd67354cd388869c224982a6b882974549'
m=json.loads(blob)
assert (m['after'],m['through'],m['release'])==('H8 H9',33,'h9-b33-v1')
replay=json.loads((src/'replay.json').read_bytes())
rows=m['parts']
assert len(rows)==118 and m['nodes']==sum(r['verified_nodes'] for r in rows)==75106161192
assert m['volumes']==sum(len(r['volumes']) for r in rows)==258
assert sum(v['size'] for r in rows for v in r['volumes'])==8201847564
assert sum(v['raw_size'] for r in rows for v in r['volumes'])==111356764586
assert replay['answers']==m['answers'] and replay['full']
record={r['history']:r for r in replay['parts']}
table=read('white-six.csv')
assert len(table)==118*221
branches={}
for row in rows:
    a,b,c,d=map(point,row['history'].split())
    assert (a,b)==(112,97) and len({a,b,c,d})==4 and row['end']==33
    v=record[row['history']]
    for key in ('sha256','verified_nodes','end'):
        assert row[key]==v[key]
    pos=len(f'H35c 33 4 112 97 {c} {d}\n'.encode())+1
    dst={}
    count=1
    for entry in table:
        if entry['black3']!=cell(c):continue
        assert entry['white4']==cell(d)
        e=point(entry['black5'])
        f=point(entry['white6'])
        assert len({a,b,c,d,e,f})==6 and e not in dst
        assert int(entry['begin'])==pos+1 and int(entry['end'])>pos+1
        pos=int(entry['end'])
        dst[e]=f
        count+=int(entry['nodes'])
    assert pos==row['raw_size'] and count==row['verified_nodes']
    assert set(dst)==set(range(225))-{a,b,c,d}
    for j in ([0] if c==flip(c) else [0,1]):
        t=flip if j else lambda u:u
        assert t(c) not in branches and m['answers'][cell(t(c))]==cell(t(d))
        branches[t(c)]=(t(d),{t(x):t(y) for x,y in dst.items()},c,j)
assert set(branches)==set(range(225))-{112,97}
thirds=read('black-thirds.csv')
assert len(thirds)==223 and {point(r['black3']) for r in thirds}==set(branches)
for row in thirds:
    d,_,c,j=branches[point(row['black3'])]
    assert d==point(row['white4']) and c==point(row['stored_black3']) and j==int(row['reflected'])
w4=bytearray([255])*225
w6=bytearray([255])*(225*225)
for b,(w,pairs,_,_) in branches.items():
    w4[b]=w
    for b5,w6pt in pairs.items():w6[225*b+b5]=w6pt
assert sum(v!=255 for v in w6)==49283
for filename,data in [('W4.bin',w4),('W6.bin',w6)]:
    (src/filename).write_bytes(data)
    print(filename,len(data),hashlib.sha256(data).hexdigest())
print("PASS 118 representatives, 223 Black 3 moves, 26078 stored and 49283 actual Black 5 moves. Index only.")
