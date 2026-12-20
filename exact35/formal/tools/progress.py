"""Summarize proof receipts. Only the Lean theorems certify logical coverage."""
import time,json,csv,shutil,collections,argparse
from pathlib import Path
import plan_parts as pp
import raw_merge
root=pp.root

def summarize():
    t=time.time()
    def read(p):return json.loads(p.read_bytes())
    def mb(n):return round(n/1e6,2)
    files={root/'cache'/x['name']:x['size'] for b in pp.parts.values() for x in b['volumes']}
    done=[p for p,z in files.items() if p.is_file() and p.stat().st_size==z]
    d={'xz':len(done),'xz_total':len(files),'downloaded_MB':mb(sum(f.stat().st_size for f in done)),
       'replayed':0,'replayed_nodes':0}
    for f in (root/'run/progress').glob('*.json'):
        d['replayed']+=1;d['replayed_nodes']+=read(f)['record']['verified_nodes']
    first=root/'run/Local01'
    checked=[]
    if (first/'All.summary.json').is_file():
        checked=read(first/'groups.json')
    d['first_modules']=len(checked)
    plans={f.parent.name:read(f) for f in pp.BASE.glob("*/plan.json")}
    selection=pp.selection()
    assert all(x in selection for x in plans)
    windows={300:0,900:0,3600:0}
    d['raw_keys']=sum(g['rows'] for g in checked)
    n=sum(g['nodes'] for g in checked)
    nseg=jobs=available=solved=0
    raw=n+sum(sum(int(r['nodes']) for r in v.values()) for v in selection.values())
    seen=0;merged=0
    for q,plan in plans.items():
        folder=pp.bloblog(q)
        stamp=folder/'All.passed'
        seen+=plan['selected_nodes'];available+=plan['effective_nodes']
        if stamp.is_file() and (pp.out_dir(q)/'All.olean').is_file():
            proof=read(stamp)
            assert pp.digest((folder/'plan.json').read_bytes())==proof['manifest']
            assert proof['keys']==plan['keys']
            checked.append(dict(keys=plan['keys'],rows=len(plan['keys']),nodes=plan['effective_nodes']))
            merged+=1
        good={f.stem:f.stat().st_mtime for f in folder.glob("P*.passed")}
        for m in plan['units']:
            if m['module'] not in good:continue
            mark=read(folder/(m['module']+'.passed'))
            assert mark['q']==q and mark['module']==m['module'] and mark['nodes']==m['nodes']
            assert (pp.out_dir(q)/(m['module']+'.olean')).is_file()
            age=t-good[m['module']]
            nseg+=1;jobs+=m['jobs'];solved+=m['nodes']
            for w in windows:
                if age<w:windows[w]+=m['nodes']
    c=raw_merge.summary(checked)
    d.update({'plans':len(plans),'branches':len(selection),'merged':merged,
       'modules_done':nseg,'modules_ready':sum(len(v['units']) for v in plans.values()),
       'jobs_done':jobs,'key_classes_closed':c['distinct'],'representatives':c['representatives'],
       'physical':c['physical'],'covered':c['full_coverage'],'checked_nodes':n+solved,
       'prepared_nodes':n+available,'selected_before_internal_reduction':raw,
       'node_ceiling':raw-seen+available,'observed_saving_pct':round(100*(seen-available)/max(seen,1),2),
       'free_GB':{'project':round(shutil.disk_usage(root).free/1e9,2),'build':round(shutil.disk_usage(pp.store()).free/1e9,2)}})
    d['rates']={w:dict(nodes_per_second=round(rate/w),remaining_hours_if_same_speed=round((d['node_ceiling']-n-solved)*w/max(rate,1)/3600,2) if rate else None) for w,rate in windows.items()}
    return d

if __name__=='__main__':
    print(time.strftime('%Y-%m-%d %H:%M:%S'))
    print(json.dumps(summarize(),indent=2))
