"""Extract H35c payloads, prove the rows in Lean and retain the build receipts.

Only the checked judgments and the D4 coverage test enter the theorem.
Neither the scheduling manifest nor the build receipts are proof inputs.
"""
from pathlib import Path
import argparse, csv, hashlib, json, lzma, os, subprocess, sys, time, collections,concurrent.futures

formal=Path(__file__).resolve().parents[1]
root=formal.parent
lib=formal/'.lake/build/lib/lean'
ir=formal/'.lake/build/ir/Lower'
def digest(x):return hashlib.sha256(x).hexdigest()
def write(p,x):
    if isinstance(x,str):x=x.encode("utf8")
    if p.is_file():
        if p.read_bytes()==x:return
        raise RuntimeError("different data already present at "+str(p))
    p.parent.mkdir(parents=True,exist_ok=True)
    t=p.with_suffix(p.suffix+'.temp')
    t.write_bytes(x)
    t.replace(p)

def point(c):return (15-int(c[1:]))*15+ord(c[0])-65
def folders(label):
    if not label.isascii() or not label.isalnum():raise ValueError(label)
    return formal/'data'/label,formal/'Lower'/label,lib/'Lower'/label,root/'run'/label
def rows_for_batch(label,index,rows,raw):
    data,src,_,logs=folders(label)
    module=f'P{index:05d}'
    ordinal=f'{label}.{module}'
    records=[];offset=0;parts=[]
    for row in rows:
        b,e=int(row['b']),int(row['e'])
        x,y=int(row['begin']),int(row['end'])
        assert b==point(row['black3']) and e==point(row['black5'])
        assert raw[x-1]==point(row['white6'])
        parts.append(raw[x:y])
        assert 0<y-x==int(row['bytes'])==len(parts[-1])
        records.append(f'  (({b},{e}),{offset},{offset+y-x})')
        offset+=y-x
    blob=b''.join(parts)
    script=f'''import Lower.RawRows
namespace Renju.Lower.{ordinal}
set_option maxHeartbeats 0
set_option maxRecDepth 5000
def inputs : List RawRows.Entry := [
{(','+chr(10)).join(records)}]
def keys : List Rows.Key := inputs.map Prod.fst
private def data : ByteArray := book% "data/{label}/{module}.bin"
private theorem checked : inputs.all (RawRows.accept data) = true := by native_decide
theorem done : D4.Verified 14 keys := RawRows.verified checked
end Renju.Lower.{ordinal}
'''
    write(data/(module+'.bin'),blob)
    write(src/(module+'.lean'),script)
    info=dict(module=module,group=label,rows=len(records),bytes=len(blob),sha=digest(blob),
              nodes=sum(int(r["nodes"]) for r in rows),keys=[[int(r['b']),int(r['e'])] for r in rows])
    write(logs/(module+'.json'),json.dumps(info,sort_keys=True))
    return info

def generate(plan,label,goal,one=False):
    target=collections.defaultdict(list)
    for row in csv.DictReader(plan.open(encoding='utf-8-sig')):
        target[row['black3']].append(row)
    m=json.loads((formal/'data/manifest.json').read_bytes())
    groups=[]
    for q in m['parts']:
        b=q['history'].split()[2]
        if not target.get(b):continue
        pieces=[]
        for v in q['volumes']:
            z=root/'cache'/v['name']
            assert z.name==v['name'] and digest(z.read_bytes())==v['sha256']
            a=lzma.decompress(z.read_bytes())
            assert len(a)==v['raw_size'] and digest(a)==v['raw_sha256']
            pieces.append(a)
        raw=b''.join(pieces)
        assert digest(raw)==q['sha256']
        current=[];n=0
        for row in target[b]:
            if current and (n+int(row["nodes"])>goal or len(current)>=75):
                groups.append(rows_for_batch(label,len(groups),current,raw))
                if one:return
                current=[];n=0
            current.append(row);n+=int(row["nodes"])
        if current:groups.append(rows_for_batch(label,len(groups),current,raw))
        print(b,len(groups),sum(i['rows'] for i in groups),flush=True)
        if one:return
    assert sum(i['rows'] for i in groups)==sum(map(len,target.values()))
    write(folders(label)[3]/'groups.json',json.dumps(groups,sort_keys=True))
    print(len(groups),'batches',sum(i['nodes'] for i in groups),'nodes')

def prove(label,name):
    data,src,out,logs=folders(label)
    cfg=json.loads((ir/'Seed.setup.json').read_bytes())
    cfg['name']='Lower.'+label+'.'+name
    setup=logs/(name+'.setup.json')
    setup.write_text(json.dumps(cfg),encoding='utf8')
    meta=json.loads((logs/(name+'.json')).read_bytes())
    assert digest((data/(name+'.bin')).read_bytes())==meta['sha']
    out.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=str(lib),LEAN_NUM_THREADS='1')
    env['PATH']=str(lib)+os.pathsep+str(lib.parent)+os.pathsep+env['PATH']
    t=time.perf_counter()
    log=logs/(name+'.log')
    with log.open('wb') as f:
        cmd=['lean.exe','-j1','-M','2100','--setup',str(setup),'-o',str(out/(name+'.olean')),str(src/(name+'.lean'))]
        p=subprocess.run(cmd,cwd=formal,env=env,stdout=f,stderr=subprocess.STDOUT)
    secs=round(time.perf_counter()-t,3)
    result={**meta,"seconds":secs,"code":p.returncode}
    if p.returncode==0:
        dest=out/(name+'.olean')
        result['olean']=digest(dest.read_bytes())
        result['source']=digest((src/(name+'.lean')).read_bytes())
        (logs/(name+'.passed')).write_text(json.dumps(result,sort_keys=True),encoding='utf8')
    print(time.strftime('%H:%M:%S'),name,meta["nodes"],meta['rows'],secs,p.returncode,flush=True)
    return result

def run_all(label,workers):
    data,src,out,logs=folders(label)
    groups=json.loads((logs/'groups.json').read_bytes())
    todo=[]
    for g in groups:
        name=g['module']
        stamp=logs/(name+'.passed')
        if stamp.exists():
            r=json.loads(stamp.read_bytes())
            if r['source']==digest((src/(name+'.lean')).read_bytes()) and r['olean']==digest((out/(name+'.olean')).read_bytes()) and r['sha']==digest((data/(name+'.bin')).read_bytes()):continue
        todo.append(name)
    print("pending",len(todo),flush=True)
    errors=0
    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        pending=set()
        while todo or pending:
            if (logs/'pause').exists() or errors>=6:todo.clear()
            while len(pending)<workers and todo:
                pending.add(pool.submit(prove,label,todo.pop(0)))
            if not pending:break
            done,pending=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
            for job in done:errors+=job.result()['code']!=0
    if errors:sys.exit(1)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=['extract','one','prove','pilot'])
    parser.add_argument('--label',default='Local01')
    parser.add_argument('--plan',type=Path,default=root/'run/symmetry_cached.csv')
    parser.add_argument('--target',type=int,default=1600000)
    parser.add_argument('--workers',type=int,default=8)
    args=parser.parse_args()
    if args.action in ('extract','pilot'):generate(args.plan,args.label,args.target,args.action=='pilot')
    if args.action in ('one','pilot'):sys.exit(prove(args.label,'P00000')['code'])
    if args.action=='prove':run_all(args.label,args.workers)
