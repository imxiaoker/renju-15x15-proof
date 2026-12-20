"""Create a portable source archive. Generated proof payloads come from the XZ volumes."""
import argparse, hashlib, json, re, zipfile
from pathlib import Path
from raw_build import formal,root,digest

def entries(snapshot):
    for f in ('README.md','README.en.md','REPRODUCE.md','REPRODUCE.en.md','RESULTS.md','RESULTS.en.md'):
        yield f,root/f
    for f in ('pins.json','replay_all.py','binary.hpp','symmetry_cached.csv','symmetry_missing.csv','symmetry_coverage.csv'):
        yield 'run/'+f,root/'run'/f
    for record in json.loads((root/'run/pins.json').read_bytes())['files']:
        f='upstream/'+record['path']
        yield f,root/f
    for f in ('lean-toolchain','lakefile.lean','lake-manifest.json','Lower.lean','AuditLower.lean','Combine.lean'):
        yield 'formal/'+f,formal/f
    for pattern in ('tools/*.py','tools/Exact.lean.in','Lower/**/*.lean','data/*','data/batch/*','UpperProof/**/*'):
        for file in sorted(formal.glob(pattern)):
            relative=file.relative_to(formal)
            if not file.is_file() or any(i in relative.parts for i in ('Local01','.lake','.git','__pycache__')):continue
            yield file.relative_to(root).as_posix(),file
    name,group=('BoundsSnapshot','Snapshot') if snapshot else ('Exact','Solutions')
    for f in (name+'.lean','Proofs/'+group+'.lean'):
        yield 'formal/'+f,formal/f
    folder=root/'run/Segmented'
    data=json.loads((folder/(name+'.json')).read_bytes())
    assert data['name']==name and data['kernel_replay']
    if not snapshot:
        assert data['info']['full_coverage'] and data['info']['physical']==49283
        replay=json.loads((root/'run/local-replay.json').read_bytes())
        assert replay['full'] and replay['verified_nodes']==75106161192
        yield 'records/local-replay.json',root/'run/local-replay.json'
        yield 'formal/AfterH9.lean',formal/'AfterH9.lean'
        for f in ('AfterH9.log','AfterH9.replay.log'):
            yield 'records/'+f,folder/f
    for f in (name+'.json',name+'.log',name+'.replay.log','Proofs.'+group+'.log'):
        yield 'records/'+f,folder/f
    for q in data['branches']:
        for f in ('All.passed','plan.json','index.log'):
            yield 'records/branches/'+q+'/'+f,folder/q/f

def package(out,snapshot):
    if out.exists():raise FileExistsError(out)
    target=out.with_suffix(out.suffix+'.new')
    hashes={}
    with zipfile.ZipFile(target,'x',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for name,path in entries(snapshot):
            if name in hashes or '..' in Path(name).parts or Path(name).is_absolute():raise ValueError(name)
            assert path.is_file() and path.resolve().is_relative_to(root)
            data=path.read_bytes()
            z.writestr(name,data)
            hashes[name]=digest(data)
        ledger=''.join(f'{sha}  {name}\n' for name,sha in sorted(hashes.items()))
        z.writestr('SOURCE-SHA256SUMS',ledger.encode('utf8'))
    with zipfile.ZipFile(target) as archive:
        assert set(archive.namelist())==set(hashes)|{'SOURCE-SHA256SUMS'}
        for path,sha in hashes.items():assert digest(archive.read(path))==sha,path
        for name in (x for x in hashes if '/' not in x and x.endswith('.md')):
            for link in re.findall(r'\]\(([^)]+)\)',archive.read(name).decode('utf8')):
                if link.startswith('https://'):continue
                assert link.split('#')[0] in hashes,(name,link)
    target.rename(out)
    checksum=digest(out.read_bytes())
    out.with_suffix(out.suffix+'.sha256').write_text(f'{checksum}  {out.name}\n',encoding='utf-8')
    print('PASS',out.name,len(hashes),'files',out.stat().st_size,'bytes',checksum)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('output',type=Path)
    cli.add_argument('--snapshot',action='store_true')
    opt=cli.parse_args()
    package(opt.output.resolve(),opt.snapshot)
