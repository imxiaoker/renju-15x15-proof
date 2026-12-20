"""Compile checked proof implications and discharge each opening's dependencies.
Requires Lean 4.36.0 builds of Lower.SeedFast, Lower.SeedCatalog and Lower.SeedCompact and Lower.SeedTurnPacked. The public Lean inputs are
produced from the pinned release and the planner, not from the receipts.
"""
import collections, concurrent.futures as ft, hashlib, json, os, sys, time, subprocess
import argparse, re, shutil, traceback, zlib
from pathlib import Path
import plan_parts as p
from raw_build import lib,ir,formal,root,digest,write
from raw_merge import balanced

def configure(sample=None):
    p.disk_check()
    engine='Edges' if sample is None else p.variant(sample)
    seed={'Direct':'Catalog','Edges':'Compact','Turn':'TurnPacked'}.get(engine,engine)
    path=ir/('Seed'+seed+'.setup.json')
    settings=json.loads(path.read_bytes())
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(lib),str(p.store()/'lib')]))
    env['PATH']=os.pathsep.join([str(lib),str(lib.parent),env['PATH']])
    return settings,env

def invoke(q,mod,src,out,log,settings,env,large=False):
    out.parent.mkdir(parents=True,exist_ok=True)
    setup=log.with_suffix('.setup.json')
    cfg=dict(settings,name='Proofs.'+p.logical(q)+'.'+mod)
    p.atomic(setup,json.dumps(cfg))
    limit=int(os.environ.get('H9_BRANCH_MB','10000') if large else os.environ.get('H9_LEAF_MB','2100'))
    if limit<1:raise ValueError('invalid Lean memory budget')
    fresh=out.with_name(out.stem+f'.pending{os.getpid()}_{time.time_ns()}.olean')
    cmd=['lean.exe','-j1','-M',str(limit),'--setup',str(setup),'-o',str(fresh),str(src)]
    t=time.perf_counter()
    with log.open('wb') as f:
        result=subprocess.run(cmd,cwd=formal,env=env,stdout=f,stderr=subprocess.STDOUT)
    elapsed=round(time.perf_counter()-t,3)
    if result.returncode==0:
        if not fresh.is_file() or not fresh.stat().st_size:raise RuntimeError('missing '+str(fresh))
        fresh.replace(out)
        setup.unlink(missing_ok=True)
    return result.returncode,elapsed

def paths(rec):
    q=rec['q'];mod=rec['module']
    assert q in p.parts and re.fullmatch(r'P[0-9]{6}',mod)
    src=p.source_dir(q)/(mod+'.lean')
    out=p.out_dir(q)/(mod+'.olean')
    pack=p.stage_dir(q)/(mod+'.z')
    data=formal/'data'/p.logical(q)/(mod+'.bin')
    log=p.bloblog(q)/(mod+'.log')
    stamp=p.bloblog(q)/(mod+'.passed')
    return src,out,pack,data,log,stamp

def passed(rec,recheck=True):
    src,out,pack,data,log,stamp=paths(rec)
    if not stamp.is_file() or not out.is_file():return False
    t=json.loads(stamp.read_bytes())
    if any(t[k]!=v for k,v in rec.items()):return False
    if recheck:
        if 'catalog' in rec and digest(data.with_suffix('.idx').read_bytes())!=rec['catalog']:return False
        if digest(src.read_bytes())!=rec['source']:return False
        if digest(out.read_bytes())!=t['olean']:return False
        if digest(pack.read_bytes())!=rec['packed']:return False
    return True

def prove(rec,settings,env):
    p.disk_check()
    q=rec['q'];mod=rec['module']
    src,out,pack,data,log,stamp=paths(rec)
    if 'catalog' in rec and digest(data.with_suffix('.idx').read_bytes())!=rec['catalog']:raise ValueError('index mismatch')
    if digest(src.read_bytes())!=rec['source']:raise ValueError('source mismatch '+str(src))
    z=pack.read_bytes()
    if digest(z)!=rec['packed']:raise ValueError('stage mismatch '+str(pack))
    fixed=rec.get('codec')=='fixed'
    blob=zlib.decompress(z[4:],-15) if fixed else zlib.decompress(z)
    if fixed and int.from_bytes(z[:4],'big')!=len(blob):raise ValueError('bad size')
    if digest(blob)!=rec['sha']:raise ValueError('payload mismatch '+str(pack))
    write(data,z if fixed else blob)
    rc,secs=invoke(q,mod,src,out,log,settings,env)
    if rc==0:
        assert out.is_file() and out.stat().st_size>0
        p.atomic(stamp,json.dumps({**rec,'olean':digest(out.read_bytes()),'seconds':secs},sort_keys=True))
        # Remove only this process's temporary expansion of the saved compressed payload.
        allowed=(formal/'data'/p.logical(q)).resolve(strict=True)
        if data.resolve(strict=True).parent==allowed and not data.is_symlink() and digest(data.read_bytes())==rec['packed' if fixed else 'sha']:
            data.unlink()
    print(f"{time.strftime('%H:%M:%S')} {q} {mod} {rec['jobs']} {rec['nodes']} {secs} {rc}",flush=True)
    return rc==0

def merge(record,settings,env):
    q=record['q'];tag=p.logical(q)
    units=record['units']
    names=[x['module'] for x in units]
    assert all(passed(r,recheck=False) for r in units)
    imports='\n'.join(f'import Proofs.{tag}.{name}' for name in names)
    jobs=balanced([name+'.jobs' for name in names],'++')
    checked=balanced([name+'.done' for name in names],'Parts.join')
    keys=','.join(f'({b},{e})' for b,e in record['keys'])
    text=f'''{imports}
namespace Renju.Lower.{tag}
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def items : List Parts.Job := {jobs}
def keys : List Rows.Key := [{keys}]
theorem valid : Parts.Checked items := {checked}
theorem allDependencies : Parts.closed items = true := by native_decide
theorem allRoots : Parts.covers items keys = true := by native_decide
theorem done : D4.Verified 14 keys := Parts.rows valid allDependencies allRoots
end Renju.Lower.{tag}
'''
    src=p.source_dir(q)/'All.lean';out=p.out_dir(q)/'All.olean'
    log=p.bloblog(q)/'All.log'
    write(src,text)
    rc,elapsed=invoke(q,'All',src,out,log,settings,env,True)
    print(time.strftime('%H:%M:%S'),'merge',q,len(names),len(record['keys']),elapsed,rc,flush=True)
    if rc==0:
        p.atomic(p.bloblog(q)/'All.passed',json.dumps(dict(
            q=q,keys=record['keys'],nodes=record['effective_nodes'],jobs=record['jobs'],
            olean=digest(out.read_bytes()),source=digest(src.read_bytes()),seconds=elapsed,
            manifest=digest((p.bloblog(q)/'plan.json').read_bytes())),sort_keys=True))
    return rc==0

def load(q):
    rec=json.loads((p.bloblog(q)/'plan.json').read_bytes())
    assert rec['q']==q
    assert len(rec['units'])>0
    return rec

def summary():
    plans={}
    for f in p.BASE.glob('*/plan.json'):
        rec=json.loads(f.read_bytes())
        plans[rec['q']]=rec
    complete=[q for q in plans if (p.bloblog(q)/'All.passed').exists()]
    count=nodes=jobs=0
    for rec in plans.values():
        for u in rec['units']:
            if (p.bloblog(rec['q'])/(u['module']+'.passed')).is_file():
                count+=1;nodes+=u['nodes'];jobs+=u['jobs']
    print("plans",len(plans),"merged",len(complete),"committed keys",sum(len(plans[q]['keys']) for q in complete))
    print("modules",count,"/",sum(len(x['units']) for x in plans.values()),
          "jobs",jobs,"nodes",nodes,"/",sum(x['effective_nodes'] for x in plans.values()))
    return plans

def run(workers,branch=None,limit=0,watch=False):
    setups={}
    allparts=list(p.selection()) if branch is None else [branch]
    seen=set();failed=[];pending={};plans={};remaining={};tasks=collections.deque()
    launched=0
    with ft.ThreadPoolExecutor(max_workers=workers) as pool:
        while True:
            if (p.BASE/'pause-proof').exists() or len(failed)>=3:break
            for q in allparts:
                folder=p.bloblog(q)
                if q in seen or not (folder/'plan.json').is_file():continue
                seen.add(q)
                rec=load(q)
                plans[q]=rec
                queue=[r for r in rec['units'] if not passed(r)]
                remaining[q]=len(queue)
                if not queue:
                    marker=folder/'All.passed'
                    out=p.out_dir(q)/'All.olean'
                    src=p.source_dir(q)/'All.lean'
                    if marker.is_file() and out.is_file() and src.is_file():
                        m=json.loads(marker.read_bytes())
                        if (m['q']==q and m['keys']==rec['keys'] and
                            m['manifest']==digest((folder/'plan.json').read_bytes()) and
                            m['olean']==digest(out.read_bytes()) and m['source']==digest(src.read_bytes())):continue
                    tasks.appendleft((q,None))
                else:
                    tasks.extend((q,r) for r in queue)
            allowed=workers
            control=p.BASE/'workers'
            if control.exists():allowed=max(1,min(workers,int(control.read_text().strip())))
            while len(pending)<allowed and tasks and (not limit or launched<limit):
                q,task=tasks.popleft()
                engine=p.variant(q)
                if engine not in setups:setups[engine]=configure(q)
                settings,env=setups[engine]
                if task is None:f=pool.submit(merge,plans[q],settings,env)
                else:f=pool.submit(prove,task,settings,env)
                pending[f]=(q,task);launched+=1
            if pending:
                ready,_=ft.wait(pending,timeout=10,return_when=ft.FIRST_COMPLETED)
                for job in ready:
                    q,task=pending.pop(job)
                    if job.result():
                        if task is not None:
                            remaining[q]-=1
                            if remaining[q]==0:tasks.appendleft((q,None))
                    else:failed.append((q,task['module'] if task else 'All'))
            elif (limit and launched>=limit) or not watch or len(seen)==len(allparts):break
            else:time.sleep(15)
    if failed:raise RuntimeError(failed)
    print('finished scheduler pass',time.strftime('%H:%M:%S'),flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--workers',type=int,default=10)
    cli.add_argument('--branch')
    cli.add_argument('--limit',type=int,default=0)
    cli.add_argument('--watch',action='store_true')
    cli.add_argument('--status',action='store_true')
    args=cli.parse_args()
    if args.status:summary()
    else:
        import msvcrt
        with (p.BASE/'proof.lock').open('a+b') as f:
            f.seek(0);msvcrt.locking(f.fileno(),msvcrt.LK_NBLCK,1)
            run(args.workers,args.branch,args.limit,args.watch)
