"""Regenerate planned modules from raw certificate streams and compare every output."""
from pathlib import Path
import sys,json
import plan_parts as pp

def one(q):
    folder=pp.bloblog(q)
    record=json.loads((folder/'plan.json').read_bytes())
    outputs=0
    def compare(p,raw):
        nonlocal outputs
        if p.name=='plan.json':
            final(p,raw)
            return
        if isinstance(raw,str):raw=raw.encode('utf-8')
        assert p.read_bytes()==raw,(str(p),len(p.read_bytes()),len(raw))
        outputs+=1
    orig=(pp.index,pp.write,pp.atomic,pp.bloblog)
    tsv=pp.index(q,record['threshold'])
    def final(path,raw):
        assert json.loads(raw)==record
    try:
        pp.index=lambda a,b:tsv
        pp.write=compare
        pp.atomic=final
        pp.bloblog=lambda _:folder/'rebuild-test'
        pp.prepare(q,pp.selection()[q],2048,4200000)
        assert outputs==len(record['units'])*(2 if q=='I15' else 3)
    finally:
        pp.index,pp.write,pp.atomic,pp.bloblog=orig
    print(q,'identical files',outputs,flush=True)
if __name__=='__main__':
    for q in sys.argv[1:]:one(q)
