"""Merge proved data modules. No proof can be built from the receipts alone."""
from pathlib import Path
import os,json,csv,sys,time,argparse,subprocess
import raw_build as b

def balanced(items,op):
    if len(items)==1:return items[0]
    m=len(items)//2
    a,c=balanced(items[:m],op),balanced(items[m:],op)
    if op=='++':return f"({a} ++ {c})"
    return f"({op} {a} {c})"

def verified(label,partial,recheck):
    data,src,out,logs=b.folders(label)
    batch=json.loads((logs/'groups.json').read_bytes())
    good=[]
    for r in batch:
        n=r['module']
        p=logs/(n+'.passed')
        if not p.is_file():
            if partial:continue
            raise ValueError("unproved: "+n)
        proof=json.loads(p.read_bytes())
        assert proof["code"]==0 and all(proof[k]==v for k,v in r.items())
        assert proof['source']==b.digest((src/(n+'.lean')).read_bytes())
        if recheck:
            assert proof['olean']==b.digest((out/(n+'.olean')).read_bytes())
            assert proof['sha']==b.digest((data/(n+'.bin')).read_bytes())
        good.append(proof)
    return good

def summary(items):
    rows=list(csv.DictReader((b.root/"run/symmetry_coverage.csv").open()))
    key=lambda row:(b.point(row["black3"]),b.point(row["black5"]))
    group={key(r):r["group"] for r in rows}
    seen={group[tuple(x)] for g in items for x in g["keys"]}
    reps=[key(r) for r in rows if r["group"] in seen]
    physical=sum(1 if x[0]%15==7 else 2 for x in reps)
    return dict(batches=len(items),keys=sum(g['rows'] for g in items),nodes=sum(g['nodes'] for g in items),
                distinct=len(seen),representatives=len(reps),physical=physical,
                full_coverage=len(reps)==26078)

def merge(label,items,name):
    data,src,out,logs=b.folders(label)
    info=summary(items)
    print(info,flush=True)
    modules=[x['module'] for x in items]
    imports='\n'.join(f'import Lower.{label}.{x}' for x in modules)
    keys=balanced([x+'.keys' for x in modules],'++')
    done=balanced([x+'.done' for x in modules],'D4.append')
    script=f'''{imports}
namespace Renju.Lower.{label}.{name}
set_option maxHeartbeats 0
set_option maxRecDepth 9000
open Renju.Lower.{label}
def selected : List Rows.Key := {keys}

theorem checked : D4.Verified 14 selected := {done}

theorem physical : Rows.AllSolved (D4.expanded selected) := D4.expanded_rows checked

theorem counts :
    selected.length = {info["keys"]} ∧
    (D4.expanded selected).length = {info["physical"]} ∧
    (D4.uncovered selected).length = {26078-info["representatives"]} := by native_decide

theorem combine {{l : List Rows.Key}} (rest : D4.Verified 14 l)
    (cover : D4.complete (selected ++ l) = true) :
    Holds 16 B2 W2 :=
  representativeOpenings (D4.representatives (D4.append checked rest) cover)
end Renju.Lower.{label}.{name}
'''
    module=f'Lower.{label}.{name}'
    cfg=json.loads((b.ir/'Seed.setup.json').read_bytes())
    cfg['name']=module
    setup=logs/(name+'.setup.json')
    setup.write_text(json.dumps(cfg),encoding='utf8')
    file=src/(name+'.lean')
    file.write_text(script,encoding='utf-8')
    env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_PATH=str(b.lib))
    env['PATH']=str(b.lib)+os.pathsep+str(b.lib.parent)+os.pathsep+env['PATH']
    t=time.perf_counter()
    proc=subprocess.run(['lean.exe','-j2','-M','4200','--setup',str(setup),'-o',str(out/(name+'.olean')),str(file)],
        env=env,cwd=b.formal)
    print(module,proc.returncode,round(time.perf_counter()-t,3),flush=True)
    if proc.returncode==0:
        (logs/(name+'.summary.json')).write_text(json.dumps(info,indent=2))
    else:sys.exit(proc.returncode)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--label',default='Local01')
    parser.add_argument('--partial',action='store_true')
    parser.add_argument('--status',action='store_true')
    parser.add_argument('--limit',type=int)
    opt=parser.parse_args()
    items=verified(opt.label,opt.partial or opt.status,not opt.status)
    if opt.status:print(summary(items))
    else:
        if opt.limit:items=items[:opt.limit]
        merge(opt.label,items,"TestMerge" if opt.partial or opt.limit else "All")
