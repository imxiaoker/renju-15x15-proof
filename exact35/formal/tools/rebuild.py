"""Offline entry point for a clean build of the fixed-H8 result on Windows."""
import argparse,hashlib,json,os,shutil,subprocess,sys,time
from pathlib import Path
from raw_build import root,formal,digest
bin_dir=formal/'tools'

def inputs(require_all):
    for name,sha in {
        'run/symmetry_cached.csv':'4c2b56b4e59f4f77b4e8e37a476363bd3fac569972ae903ded45689d593d420a',
        'run/symmetry_missing.csv':'43b0157484fb31677a54facc8b394975c4e9b5df70bd2158055a0848a7cd9f18',
        'run/symmetry_coverage.csv':'3d22a047d4271c0ec3cad1d78f37bd13ac2b7f9f3a32230718abc9bafdcdd736',
        'formal/data/selection.bin':'087745c4a3f98057e4d4cf34355bb6cc9bba9e24f8037d970bd62b012c66e27f'
    }.items():
        assert digest((root/name).read_bytes())==sha,name
    pins=json.loads((root/'run/pins.json').read_bytes())
    assert pins['commit']=='35d8663935fb2906284708faebc438ab7c295869'
    for f in pins['files']:
        relative=f['path']
        x=(root/'upstream'/relative).read_bytes()
        assert len(x)==f['size'] and hashlib.sha1(b'blob %d\0'%len(x)+x).hexdigest()==f['sha'],relative
        if relative.startswith('data/'):assert (formal/relative).read_bytes()==x
    source=formal/'UpperProof'
    for line in (source/'SOURCE-SHA256SUMS').read_text(encoding='utf-8').splitlines():
        sha,name=line.split(maxsplit=1)
        assert digest((source/name).read_bytes())==sha,name
    manifest=(formal/'data/manifest.json').read_bytes()
    assert digest(manifest)=='8666c72648cd5b2915e1143a21fb95bd67354cd388869c224982a6b882974549'
    d=json.loads(manifest)
    all_vols=[v for a in d['parts'] for v in a['volumes']]
    assert len(all_vols)==258 and len(d['parts'])==118 and d['nodes']==75106161192
    count=total=0
    for item in all_vols:
        path=root/'cache'/item['name']
        if path.exists():
            assert path.stat().st_size==item['size'] and digest(path.read_bytes())==item['sha256'],path
            count+=1;total+=item['size']
    print('Matched upstream source pins, upper source hashes and lower manifest.',flush=True)
    print('Checked',count,'of 258 XZ volumes,',total,'bytes.',flush=True)
    if require_all and count!=258:raise SystemExit("Missing XZ volumes in cache/. No download was attempted.")

def run(*args,cwd=root):
    print(time.strftime('%Y-%m-%d %H:%M:%S'),*(str(x) for x in args),flush=True)
    subprocess.run(list(map(str,args)),check=True,cwd=cwd)

def tool(name,*args):
    run(sys.executable,'-B','-u',bin_dir/(name+'.py'),*args)

def main():
    if not __debug__:raise SystemExit('Use Python without -O.')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--workers',type=int,default=8)
    cli.add_argument('--build-cache',type=Path)
    cli.add_argument('--upper',type=Path,help='Existing completed upper build from the pinned version')
    cli.add_argument('--inspect',action='store_true',help='Check all available inputs, then exit')
    cli.add_argument('--cpp',action='store_true',help='Also rerun the original C++ validator')
    args=cli.parse_args()
    if args.workers<1:cli.error('workers must be positive')
    inputs(not args.inspect)
    if args.inspect:return
    if os.name!='nt':raise SystemExit('This build driver uses Windows paths and locking.')
    if args.build_cache:os.environ['H9_BUILD']=str(args.build_cache.resolve())
    import plan_parts as pp
    cache=pp.STORAGE
    if not cache.is_absolute():raise SystemExit('Use an absolute path for the build cache.')
    marker=cache/'README.txt'
    if cache.exists() and any(cache.iterdir()):
        if not marker.is_file() or not marker.read_text(encoding='utf-8').startswith(('Renju35 Lean proof cache.', 'Lean 4 H9 lower-bound build cache.')):
            raise SystemExit('Choose an empty build cache or a previously initialized project cache.')
    else:
        cache.mkdir(exist_ok=True,parents=True)
        marker.write_text('Renju35 Lean proof cache. Contents are reproducible.\n',encoding='utf-8')
    pp.disk_check()
    if not pp.LOCATION.exists() or Path(pp.LOCATION.read_text(encoding='utf-8').strip())!=cache:
        pp.atomic(pp.LOCATION,str(cache))
    print('Proof cache',pp.store(),flush=True)
    for flag in (pp.BASE/'pause-plan',pp.BASE/'pause-proof',root/'run/Local01/pause'):
        if flag.exists():raise SystemExit('Paused by '+str(flag))
    current=subprocess.check_output(['lean','--version'],cwd=formal,text=True)
    if 'version 4.36.0' not in current:raise RuntimeError(current)
    print(current,flush=True)
    upper=args.upper.resolve() if args.upper else formal/'UpperProof'
    if not args.upper:run('lake','build','Upper',cwd=upper)
    import finish
    finish.audited_upper(upper)
    run('lake','build','Lower.Seed','Lower.SeedFast','Lower.SeedCatalog','Lower.SeedCompact',
        'Lower.SeedTurnPacked','Lower.Selection','Lower.FixedH9',cwd=formal)
    if args.cpp:
        target=root/'run/replay.exe'
        stamps=sorted((root/'run/progress').glob('*.json'))
        if not stamps:
            run(os.environ.get('CXX','g++'),'-O3','-std=c++17','-Wl,--no-insert-timestamp',
                '-include','run/binary.hpp','upstream/src/replay.cpp','-o',target)
        else:
            if not target.exists() or digest(target.read_bytes())!=json.loads(stamps[0].read_bytes())['checker']:
                raise SystemExit('C++ receipts belong to another binary. Use a fresh source tree for --cpp.')
        run(sys.executable,'-B','-u','run/replay_all.py')
    tool('split_h35c','build')
    tool('raw_build','extract')
    tool('raw_build','prove','--workers',args.workers)
    tool('raw_merge')
    tool('plan_parts')
    tool('prove_parts','--workers',args.workers)
    tool('finish','--upper',upper,'--replay')
    tool('after_h9','--upper',upper,'--replay')
if __name__=='__main__':main()
