"""Export directly playable tables for each orientation in this batch."""
import json,hashlib,sys
from concurrent.futures import ProcessPoolExecutor
import convert as conv

out=conv.here/'data/batch'
def export(row):
    raw=(out/(row["key"]+'.h35c')).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==row["sha"]
    plies=[conv.c.xy(s) for s in row['hist'].split()]
    assert row["plies"]==plies and plies[:2]==[112,97]
    w4=(conv.here/'data/W4.bin').read_bytes()
    w6=(conv.here/'data/W6.bin').read_bytes()
    items=[]
    for mirror in range(1 if plies[2]%15==7 else 2):
        b,w,e,f=[conv.c.symmetry(i,mirror) for i in plies[2:]]
        assert w4[b]==w and w6[b*225+e]==f
        path=row['key']+('-m' if mirror else '')+'.bin'
        data=conv.encode(raw,row['hist'],row['nodes'],bool(mirror))
        (out/path).write_bytes(data)
        items.append(dict(b=b,e=e,path=path,size=len(data),sha=hashlib.sha256(data).hexdigest()))
    print(row['key'],len(items),flush=True)
    return items

def run():
    rows=json.loads((out/'index.json').read_bytes())
    with ProcessPoolExecutor(max_workers=3) as pool:
        items=[item for group in pool.map(export,rows) for item in group]
    assert len({(i["b"],i["e"]) for i in items})==len(items)
    (out/'entries.json').write_text(json.dumps(items,indent=2)+'\n')
    print('complete',len(rows),len(items),sum(r['size'] for r in items),flush=True)
if __name__=='__main__':run()
