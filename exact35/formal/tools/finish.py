"""Assemble proved subtrees, check coverage in Lean, and import the matching upper bound.
Without --snapshot all selected keys and all leaf proofs are mandatory.
"""
import argparse,csv,hashlib,json,os,re,subprocess,time
from pathlib import Path
import plan_parts as pp
import prove_parts as pro
import raw_merge as rm
from raw_build import root,formal,lib,ir,digest,write

def audited_upper(upper):
    src=formal/'UpperProof'
    for line in (src/'SOURCE-SHA256SUMS').read_text(encoding='utf-8').splitlines():
        sha,path=line.split(maxsplit=1)
        assert digest((src/path).read_bytes())==sha,path
        if path.endswith(('.lean','.bin')) or path=='lean-toolchain':
            assert digest((upper/path).read_bytes())==sha,path
    directory=upper/'.lake/build/lib/lean'
    assert (directory/'Upper.olean').is_file(),directory
    return directory

def get_inputs(snapshot):
    print('Validating original modules and inputs',time.strftime('%H:%M:%S'),flush=True)
    base=rm.verified('Local01',False,not snapshot)
    assert len(base)==469 and (lib/'Lower/Local01/All.olean').is_file()
    records=[];segments=0
    for q in pp.selection():
        path=pp.bloblog(q)/'All.passed'
        if not path.exists():
            if snapshot:continue
            raise RuntimeError('unproved branch '+q)
        receipt=json.loads(path.read_bytes())
        plan=pro.load(q)
        assert receipt['manifest']==digest((pp.bloblog(q)/'plan.json').read_bytes())
        assert receipt['source']==digest((pp.source_dir(q)/'All.lean').read_bytes())
        assert receipt['olean']==digest((pp.out_dir(q)/'All.olean').read_bytes())
        assert receipt['keys']==plan['keys']
        assert all(pro.passed(rec,recheck=not snapshot) for rec in plan['units'])
        records.append(dict(q=q,keys=plan['keys'],nodes=plan['effective_nodes'],rows=len(plan['keys'])))
        segments+=len(plan['units'])
        if len(records)%10==0 or len(plan['units'])>=1000 or len(records)==89:
            print(time.strftime('%H:%M:%S'),'validated',len(records),'branches',segments,'segments, last',q,flush=True)
    info=rm.summary(base+records)
    assert len(records)>0
    if not snapshot:
        assert len(records)==89 and info['full_coverage'] and info['physical']==49283
        assert info['keys']==info['distinct']==17664
    return [r['q'] for r in records],info,segments

def make_text(qs,counts,snapshot):
    imports=['import Lower.Local01.All']+['import Proofs.'+pp.logical(q)+'.All' for q in qs]
    keys=rm.balanced([pp.logical(q)+'.keys' for q in qs],'++')
    checked=rm.balanced([pp.logical(q)+'.done' for q in qs],'D4.append')
    name='Snapshot' if snapshot else 'Solutions'
    body='\n'.join(imports)+f"""
namespace Renju.Lower.{name}
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def selected : List Rows.Key := Local01.All.selected ++ {keys}

theorem checked : D4.Verified 14 selected :=
  D4.append Local01.All.checked {checked}

theorem actual : Rows.AllSolved (D4.expanded selected) := D4.expanded_rows checked

theorem counts :
    selected.length = {counts['keys']} ∧
    (D4.signatures selected).size = {counts['distinct']} ∧
    (D4.expanded selected).length = {counts['physical']} ∧
    (D4.uncovered selected).length = {26078-counts['representatives']} := by native_decide
"""
    if snapshot:
        body+="""
theorem ifRemaining (rest : D4.Verified 14 (D4.uncovered selected)) :
    Holds 16 B2 W2 :=
  representativeOpenings (D4.afterPartial checked rest)
"""
    else:
        body+="""
theorem complete : D4.complete selected = true := by native_decide

theorem defended : Holds 16 B2 W2 :=
  representativeOpenings (D4.representatives checked complete)
"""
    return body+f'\nend Renju.Lower.{name}\n'

def check(path,out,name,env,setup=None):
    out.parent.mkdir(parents=True,exist_ok=True)
    log=pp.BASE/(name+'.log')
    limit=int(os.environ.get('H9_FINAL_MB','26000'))
    if limit<1:raise ValueError('invalid Lean memory budget')
    cmd=['lean.exe','-j2','-M',str(limit)]
    if setup:
        cfg=pp.BASE/(name+'.setup.json')
        pp.atomic(cfg,json.dumps(dict(setup,name=name)))
        cmd+=['--setup',str(cfg)]
    # Lean's native writer cannot always replace a previous .olean on exFAT.
    # Publish a freshly checked file only after a successful invocation.
    fresh=out.with_name(out.stem+f'.pending{os.getpid()}_{time.time_ns()}.olean')
    cmd+=['-o',str(fresh),str(path)]
    print('checking',name,time.strftime('%H:%M:%S'),flush=True)
    t=time.time()
    with log.open('wb') as f:
        r=subprocess.run(cmd,env=env,cwd=formal,stdout=f,stderr=subprocess.STDOUT)
    if r.returncode:
        print(log.read_text(encoding='utf-8',errors='replace')[:950])
        raise RuntimeError(f'{name} returned {r.returncode}')
    if not fresh.is_file() or not fresh.stat().st_size:raise RuntimeError('missing '+str(fresh))
    fresh.replace(out)
    print(name,'PASS',round(time.time()-t,2),'s',flush=True)
    return log

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--upper',type=Path,default=formal/'UpperProof')
    cli.add_argument('--snapshot',action='store_true')
    cli.add_argument('--replay',action='store_true')
    opt=cli.parse_args()
    upper=audited_upper(opt.upper.resolve())
    qs,info,n=get_inputs(opt.snapshot)
    print('merged branches',len(qs),'segmented modules',n,info,flush=True)
    name='Snapshot' if opt.snapshot else 'Solutions'
    text=make_text(qs,info,opt.snapshot)
    path=formal/'Proofs'/(name+'.lean')
    if opt.snapshot:pp.atomic(path,text)
    else:write(path,text)
    out=pp.store()/'lib/Proofs'/(name+'.olean')
    settings,env=pro.configure('K13')
    check(path,out,'Proofs.'+name,env,settings)
    env['LEAN_PATH']=os.pathsep.join([str(upper),str(lib),str(pp.store()/'lib')])
    target='BoundsSnapshot' if opt.snapshot else 'Exact'
    summary={'info':info,'branches':qs,'segments':n,'name':target}
    if not opt.snapshot:
        source=(formal/'tools/Exact.lean.in').read_bytes()
        write(formal/'Exact.lean',source)
    log=check(formal/(target+'.lean'),lib/(target+'.olean'),target,env)
    audit=log.read_text(encoding='utf-8')
    if 'sorryAx' in audit or 'declaration uses' in audit:raise RuntimeError('unexpected diagnostic')
    summary['native_decide']=audit.count('._native.native_decide.ax_')
    expected=469+n+2*len(qs)+35+1+(not opt.snapshot)
    assert summary['native_decide']==expected,(summary['native_decide'],expected)
    print('native_decide',expected,flush=True)
    if not opt.snapshot:
        counts={name:int(n) for name,n in re.findall(r'([A-Za-z0-9]+) uses ([0-9]+) native computations',audit)}
        wanted=dict(renju35=35,lower35=expected-35,through34=expected-35,
                    value35=expected,sharp35=expected,optimalPair=expected)
        assert counts==wanted,(counts,wanted)
        summary['native_by_theorem']=counts
    if opt.replay:
        with (pp.BASE/(target+'.replay.log')).open('wb') as f:
            subprocess.run(['leanchecker.exe','--fresh','-v',target],env=env,cwd=formal,
                stdout=f,stderr=subprocess.STDOUT,check=True)
        print('leanchecker --fresh PASS',flush=True)
    summary['kernel_replay']=opt.replay
    summary['verified_at']=time.strftime('%Y-%m-%dT%H:%M:%S%z')
    pp.atomic(pp.BASE/(target+'.json'),json.dumps(summary,indent=2))
if __name__=='__main__':main()
