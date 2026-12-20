"""Offline planner for independently checked, cut-aware modules.
Generate all selected six-ply continuations from whole, pinned release volumes.
No full decompressed tree is written to disk.
"""
import argparse, collections, csv, functools, hashlib, io, json, lzma, os
from pathlib import Path
import re, shutil, subprocess, sys, time, zlib
import segments
from raw_build import formal,root,write,digest,point

BASE=root/'run/Segmented'
BASE.mkdir(exist_ok=True)
LOCATION=root/'run/cache-location.txt'
STORAGE=Path(os.environ.get('H9_BUILD') or
    (LOCATION.read_text(encoding='utf-8').strip() if LOCATION.is_file() else root/'build-cache'))
def store():
    if not STORAGE.is_absolute() or not STORAGE.is_dir():raise RuntimeError("cache path unavailable")
    if not (STORAGE/'README.txt').is_file():raise RuntimeError("not an initialized project cache")
    return STORAGE
def disk_check(min_free=12_000_000_000):
    if shutil.disk_usage(store()).free<min_free:raise RuntimeError("low space in build cache")
def atomic(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    new=path.with_suffix(path.suffix+'.new')
    new.write_bytes(data if isinstance(data,bytes) else str(data).encode('utf8'))
    new.replace(path)

MANIFEST=(formal/"data/manifest.json").read_bytes()
assert digest(MANIFEST)=='8666c72648cd5b2915e1143a21fb95bd67354cd388869c224982a6b882974549'
parts={p['history'].split()[2]:p for p in json.loads(MANIFEST)['parts']}
def selection():
    selected=collections.defaultdict(dict)
    for row in csv.DictReader((root/'run/symmetry_missing.csv').open(encoding='utf8')):
        selected[row['black3']][int(row['begin'])]=row
    assert sum(map(len,selected.values()))==12354
    return selected

def volumes(q):
    return [root/'cache'/v['name'] for v in parts[q]['volumes']]
def ready(q):
    return all(p.is_file() and p.stat().st_size==v['size'] for p,v in zip(volumes(q),parts[q]['volumes']))
def bloblog(q):return BASE/q
def logical(q):return 'Solid'+q
def stage_dir(q):return store()/'stage'/q
def out_dir(q):return store()/'lib'/'Proofs'/logical(q)
def source_dir(q):return formal/'Proofs'/logical(q)

def chunks(q):
    for file in volumes(q):
        with lzma.open(file,'rb') as src:
            while block:=src.read(1<<20):yield block

def trans(t,p):
    x,y=p%15,p//15
    if t&4:x,y=y,x
    if t&1:x=14-x
    if t&2:y=14-y
    return 1<<(y*15+x)

D4=[[trans(t,p) for p in range(225)] for t in range(8)]
def indices(v):
    out=[]
    while v:
        p=v.bit_length()-1
        out.append(p);v^=1<<p
    return out
def orient(t,x):
    b=0
    for p in x:b |= t[p]
    return b
def signature(x):
    k,b,w=x
    a,c=indices(b),indices(w)
    return (k,*min((orient(t,a),orient(t,c)) for t in D4))

def index(q,threshold):
    folder=bloblog(q)
    folder.mkdir(parents=True,exist_ok=True)
    result=folder/f'cuts-{threshold}.tsv'
    receipt=folder/f'cuts-{threshold}.sha256'
    if result.exists() and receipt.exists() and receipt.read_text()==digest(result.read_bytes()):
        return result
    temp=folder/(result.name+'.tmp')
    assert ready(q)
    for path,v in zip(volumes(q),parts[q]['volumes']):
        assert path.name==v['name'] and digest(path.read_bytes())==v['sha256']
    cmd=[str(root/'run/split_h35c.exe'),'--threshold',str(threshold)]
    raw=hashlib.sha256()
    with temp.open("wb") as f, (folder/'index.log').open("wb") as log, subprocess.Popen(cmd,
            stdin=subprocess.PIPE,stdout=f,stderr=log) as p:
        with p.stdin:
            for block in chunks(q):raw.update(block);p.stdin.write(block)
        assert p.wait()==0
    assert raw.hexdigest()==parts[q]['sha256']
    temp.replace(result)
    atomic(receipt,digest(result.read_bytes()))
    return result

def compact(group,cap=524288):
    # Equal history-independent positions need only one checked continuation.
    # Reinsert small, single-use pieces before writing Lean's obligations.
    waiting=[{} for _ in range(15)]
    selected=[]
    uses={}
    chosen={}
    sig={}
    for x in group:
        code=signature(x.goal)
        waiting[14][code]=[x]
        sig[x.start]=code
    for k in range(14,3,-1):
        for code,occurrences in waiting[k].items():
            x=min(occurrences,key=lambda t:(t.nodes,t.stop-t.start,t.start))
            chosen[code]=x;uses[code]=len(occurrences)
            for c in x.children:
                key=signature(c.goal)
                sig[c.start]=key
                waiting[c.goal[0]].setdefault(key,[]).append(c)
        waiting[k].clear()
    alive=set()
    for code,x in reversed(chosen.items()):
        breaks=[];cand=[]
        for c in x.children:
            if uses[sig[c.start]]>1:breaks.append(c)
            else:
                assert chosen[sig[c.start]] is c and id(c) in alive
                cand.append(c)
        for c in sorted(cand,key=lambda v:v.size):
            if x.size+c.size-1<=cap:
                breaks.extend(c.children)
                x.size+=c.size-1
                alive.remove(id(c))
            else:breaks.append(c)
        x.children=sorted(breaks,key=lambda y:y.start)
        assert x.stop-x.start-sum(y.stop-y.start-1 for y in breaks)==x.size
        alive.add(id(x))
    return alive

def forests(q,tsv,req):
    count=nodes=0;selected=0
    group=[];n=0
    with tsv.open(encoding='ascii') as source:
        for x in segments.iter_nodes(source):
            if x.goal[0]!=14:continue
            count+=1;nodes+=x.nodes
            if x.start in req:
                row=req[x.start]
                b,e=int(row['b']),int(row['e'])
                assert x.stop==int(row['end']) and x.nodes==int(row['nodes'])
                assert x.goal==(14,(1<<112)|(1<<b)|(1<<e),(1<<97)|(1<<point(row['white4']))|(1<<point(row['white6'])))
                selected+=1
                group.append(x);n+=x.stop-x.start
                if n>=450_000_000:
                    yield group;group=[];n=0
    if group:yield group
    assert count==221 and nodes+1==parts[q]['verified_nodes'] and len(req)==selected

class Stream:
    def __init__(self,q):
        self.source=iter(chunks(q))
        self.block=b''
        self.pos=0
        self.end=0
        self.digest=hashlib.sha256()
    def read(self,to,collect=None):
        assert self.pos<=to
        while self.pos<to:
            if self.pos==self.end:
                self.block=next(self.source)
                self.digest.update(self.block)
                self.end+=len(self.block)
            n=min(to,self.end)
            if collect is not None:
                origin=self.end-len(self.block)
                collect.extend(self.block[self.pos-origin:n-origin])
            self.pos=n
    def finish(self,q):
        self.read(parts[q]['raw_size'])
        assert next(self.source,None) is None
        assert self.digest.hexdigest()==parts[q]['sha256']
def assemble(x,raw,needed):
    raw.read(x.start)
    if id(x) not in needed:
        raw.read(x.stop)
        return
    collecting=True
    blob=bytearray()
    for child in x.children:
        raw.read(child.start,blob)
        yield from assemble(child,raw,needed)
        if collecting:blob.append(247)
    raw.read(x.stop,blob)
    if collecting:
        assert len(blob)==x.size
        yield x,blob

def word(v):return int(v).to_bytes(4,'big')
def encode(goal):
    k,b,w=goal
    return bytes([k])+b.to_bytes(29,'big')+w.to_bytes(29,'big')
def serialize(items):
    blob=bytearray()
    header=bytearray(word(len(items)))
    deps=bytearray()
    n=4+75*len(items)
    for x,part in items:
        header.extend(encode(x.goal))
        header.extend(word(len(blob))+word(len(blob)+len(part)))
        header.extend(word(n+len(deps))+word(len(x.children)))
        blob.extend(part)
        for child in x.children:deps.extend(encode(child.goal))
    assert len(header)==n
    return bytes(header+deps),bytes(blob)

# The pilot used literal jobs. The first 31 cataloged branches used DirectParts.
# Record this choice to reproduce the emitted sources byte for byte.
DIRECT=frozenset("H13 H4 I1 I13 I14 I3 J1 J2 J4 K1 K14 K6 L1 L12 L13 L2 L5 M10 M2 M3 M4 M5 M7 N11 N12 N2 N3 N4 O11 O12 O4".split())
TURN=frozenset("J13 I12 H11 I11 J11 H10 I10 J10 K10 L10 I9 J9 K9 L9 I8 J8 K8 M8 H7 I7 J7 K7 L7 H6 I6 L6 M6 H5 I4 K4 L4 H3".split())
def variant(q):
    if q=='I15':return 'Fast'
    if q in DIRECT:return 'Direct'
    return 'Turn' if q in TURN else 'Edges'

def unit(q,seq,items):
    mod=f'P{seq:06d}'
    tag=logical(q)+'.'+mod
    engine=variant(q)
    if engine=='Fast':
        desc,blob=segments.pack(items)
        extra={}
        script=f"""import Lower.FastParts
namespace Renju.Lower.{tag}
set_option maxHeartbeats 0
set_option maxRecDepth 6000
def jobs : List Parts.Job := [
{desc}]
private def data : ByteArray := book% "data/{logical(q)}/{mod}.bin"
private theorem ok : jobs.all (FastParts.run data) = true := by native_decide
theorem done : Parts.Checked jobs := FastParts.byData ok
end Renju.Lower.{tag}
"""
    else:
        meta,blob=serialize(items)
        extra={'catalog':digest(meta)}
        write(formal/'data'/logical(q)/(mod+'.idx'),meta)
        catalog='Catalog' if engine=='Direct' else 'Catalog'+engine
        script=f"""import Lower.{catalog}
namespace Renju.Lower.{tag}
set_option maxHeartbeats 0
def jobs : List Parts.Job := Catalog.jobs (book% "data/{logical(q)}/{mod}.idx")
private def data : ByteArray := book% "data/{logical(q)}/{mod}.bin"
private theorem ok : jobs.all ({engine}Parts.run data) = true := by native_decide
theorem done : Parts.Checked jobs := {engine}Parts.byData ok
end Renju.Lower.{tag}
"""
    if engine in ('Edges','Turn'):
        script=script.replace('import Lower.'+catalog,'import Lower.'+catalog+'\nimport Lower.Packed')
        script=script.replace(' := book%',' := packed%')
        extra['codec']='fixed'
    src=source_dir(q)/(mod+'.lean')
    write(src,script)
    if extra.get('codec')=='fixed':
        enc=zlib.compressobj(6,zlib.DEFLATED,-15,8,zlib.Z_FIXED)
        packed=word(len(blob))+enc.compress(blob)+enc.flush()
        assert zlib.decompress(packed[4:],-15)==blob and len(blob)<=16777216
    else:packed=zlib.compress(blob,level=3)
    path=stage_dir(q)/(mod+'.z')
    write(path,packed)
    return dict(q=q,module=mod,**extra,source=digest(src.read_bytes()),sha=digest(blob),packed=digest(packed),
                raw_bytes=len(blob),stored=len(packed),nodes=sum(x.cost for x,_ in items),
                jobs=len(items),roots=[x.start for x,_ in items if x.goal[0]==14])

def prepared(q):
    path=bloblog(q)/'plan.json'
    if not path.is_file():return False
    rec=json.loads(path.read_bytes())
    if rec['q']!=q or not rec['units']:raise ValueError('bad plan '+q)
    missing=[]
    for row in rec['units']:
        mod=row['module']
        assert re.fullmatch(r'P[0-9]{6}',mod) and row['q']==q
        pack=stage_dir(q)/(mod+'.z')
        if not pack.is_file() or pack.stat().st_size!=row['stored']:missing.append(pack)
        source=source_dir(q)/(mod+'.lean')
        if not source.is_file():missing.append(source)
        if 'catalog' in row:
            catalog=formal/'data'/logical(q)/(mod+'.idx')
            if not catalog.is_file():missing.append(catalog)
    if missing:print('Restaging',q,'missing or mismatched',len(missing),'files, first:',missing[0],flush=True)
    return not missing

def prepare(q,req,threshold,target):
    if variant(q)=='Fast':threshold,target=131072,4800000
    disk_check()
    groupfile=bloblog(q)/'plan.json'
    if groupfile.exists() and prepared(q):return
    begin=time.monotonic()
    tsv=index(q,threshold)
    print(time.strftime("%H:%M:%S"),q,'roots',len(req),'index',round(time.monotonic()-begin,1),flush=True)
    stream=Stream(q)
    units=[];batch=[];n=edges=0
    wanted_nodes=kept=0
    for roots in forests(q,tsv,req):
        wanted_nodes+=sum(x.nodes for x in roots)
        needed=compact(roots,0 if variant(q)=='Fast' else 524288)
        kept+=len(needed)
        for x in roots:
            for job,block in assemble(x,stream,needed):
                if batch and (n+len(block)>target or len(batch)>=1024 or edges+len(job.children)>6000):
                    units.append(unit(q,len(units),batch))
                    batch=[];n=edges=0
                batch.append((job,block))
                n+=len(block);edges+=len(job.children)
    if batch:units.append(unit(q,len(units),batch))
    stream.finish(q)
    assert sum(u['jobs'] for u in units)==kept
    total=sum(u['nodes'] for u in units)
    record=dict(q=q,threshold=threshold,target=target,
        keys=[[int(v['b']),int(v['e'])] for v in req.values()],
        jobs=kept,selected_nodes=wanted_nodes,effective_nodes=total,
        size=sum(u['raw_bytes'] for u in units),compressed=sum(u['stored'] for u in units),units=units)
    write(groupfile,json.dumps(record,sort_keys=True))
    print(time.strftime('%H:%M:%S'),q,len(units),'units',record['size'],'bytes',total,'nodes',round(time.monotonic()-begin,1),'s',flush=True)

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--threshold',type=int,default=2048)
    cli.add_argument('--target',type=int,default=4200000)
    cli.add_argument('--branch')
    cli.add_argument('--preindex',action='append',default=[],help="Wait for an external index pass on this branch")
    cli.add_argument('--watch',action='store_true')
    cli.add_argument('--lane',choices=['large','regular'],help='Disjoint subsets for parallel planning')
    opt=cli.parse_args()
    selected=selection()
    pause=BASE/'pause-plan'
    if opt.lane:
        pause=BASE/('pause-'+opt.lane)
        selected={q:v for q,v in selected.items() if
                  (parts[q]['raw_size']>6000000000)==(opt.lane=='large')}
    if opt.branch:
        if opt.branch not in selected:raise ValueError('unknown branch '+opt.branch)
        selected={opt.branch:selected[opt.branch]}
    existing={q for q in selected if prepared(q)}
    while True:
        if pause.exists():return
        todo=[q for q in selected if q not in existing]
        if opt.branch:
            if opt.branch in todo:prepare(opt.branch,selected[opt.branch],opt.threshold,opt.target)
            return
        if not todo:break
        available=[q for q in todo if ready(q) and
            (q not in opt.preindex or (bloblog(q)/f'cuts-{opt.threshold}.sha256').is_file())]
        if not available:
            if not opt.watch:break
            time.sleep(15)
            continue
        q=min(available,key=lambda x:parts[x]['raw_size'])
        prepare(q,selected[q],opt.threshold,opt.target)
        existing.add(q)
    print("finished planner pass")
if __name__=='__main__':main()
