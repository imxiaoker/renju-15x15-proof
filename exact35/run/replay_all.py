"""Replay pinned checker's full streams as they arrive, saving one durable result per prefix."""
from pathlib import Path
import sys,os,time,hashlib,json,concurrent.futures as ft,traceback
root=Path(__file__).resolve().parents[1]
os.chdir(root)
sys.path.insert(0,str(root/'upstream'))
import verify
from h9_six import as_csv
manifest=Path('upstream/data/manifest.json').read_bytes()
assert hashlib.sha256(manifest).hexdigest()=='8666c72648cd5b2915e1143a21fb95bd67354cd388869c224982a6b882974549'
m=json.loads(manifest)
verify.layout(m)
rep=json.loads(Path('upstream/data/replay.json').read_bytes())
published={r['history']:r for r in rep['parts']}
out=Path('run/progress')
out.mkdir(exist_ok=True)
exe=Path('run/replay.exe').resolve()
checker=verify.sha_file(exe)
def save(f,raw):
    t=f.with_suffix('.partial')
    t.write_bytes(raw)
    t.replace(f)
def marker(r):
    return out/(r['history'].split()[2]+'.json')
frame=verify.frames
def acquire(v,cache,download):
    p=cache/v["name"]
    while not p.is_file():
        if Path('run/stop-replay').exists():raise RuntimeError('manual pause')
        time.sleep(1)
    return p
verify.acquire=acquire
def check(r):
    target=marker(r)
    if not target.exists():
        print('start',r['history'],flush=True)
        rec=verify.check_one(r,Path('cache'),False,exe,True)
        assert {k:v for k,v in rec.items() if k!='six'}==published[r['history']],(r['history'],published[r['history']].keys())
        save(target,json.dumps(dict(checker=checker,record=rec),sort_keys=True).encode())
    d=json.loads(target.read_bytes())
    assert d['checker']==checker and d['record']['history']==r['history']
    return d['record']
def main():
    todo=sorted(m['parts'],key=lambda r:-r['raw_size'])
    jobs={}
    records=[]
    with ft.ThreadPoolExecutor(6) as pool:
        while todo or jobs:
            if Path('run/stop-replay').exists():break
            for fut in list(jobs):
                if fut.done():
                    records.append(fut.result());jobs.pop(fut)
                    print('PROGRESS',len(records),sum(r['verified_nodes'] for r in records),time.strftime('%H:%M:%S'),flush=True)
            for r in list(todo):
                if len(jobs)>=6:break
                if not marker(r).exists():
                    if not (Path('cache')/r['volumes'][0]['name']).exists():continue
                    if len(jobs)>=4 and not all((Path('cache')/v['name']).exists() for v in r['volumes']):continue
                jobs[pool.submit(check,r)]=r
                todo.remove(r)
            time.sleep(.35)
    records.sort(key=lambda r:verify.parsed(r['history'])[2])
    assert len(records)==118
    allsix=as_csv([line for r in records for line in r.pop('six')])
    assert allsix==Path('upstream/data/white-six.csv').read_bytes()
    assert all(r==published[r['history']] for r in records)
    replies=verify.combine(records,'H9',33)
    assert len(replies)==223 and replies==m['answers'] and verify.sha_file(exe)==checker
    total=sum(r['verified_nodes'] for r in records)
    assert total==m['nodes']==75106161192
    report=dict(full=True,parts=records,verified_nodes=total,through=33,after="H8 H9",manifest_sha256=hashlib.sha256(manifest).hexdigest(),checker_sha256=checker,answers=replies)
    save(Path('run/local-replay.json'),(json.dumps(report,indent=2,sort_keys=True)+'\n').encode())
    print('PASS',total,'nodes; all 26078 sixth replies match',flush=True)
if __name__=='__main__':main()
