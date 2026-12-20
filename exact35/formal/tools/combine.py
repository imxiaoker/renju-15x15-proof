"""Type-check Combine.lean using a completed build of the matching v1.1.0 sources.
Run after lake build Lower. If no directory is passed, first build Upper in UpperProof.
"""
from pathlib import Path
import hashlib, os, subprocess, sys
root=Path(__file__).resolve().parents[1]
upper=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/'UpperProof'
source=root/'UpperProof'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for line in (source/'SOURCE-SHA256SUMS').read_text(encoding='utf8').splitlines():
    value,path=line.split(maxsplit=1)
    if path.endswith(('.lean','.bin')) or path=='lean-toolchain':
        assert digest(source/path)==digest(upper/path)==value,path
build=Path('.lake/build/lib/lean')
assert (upper/build/'Upper.olean').is_file(),f'Run lake build Upper in {upper}'
assert (root/build/'Lower.olean').is_file(),f'Run lake build Lower in {root}'
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join([str(upper/build),str(root/build)])
print('Sources and inputs match. Checking Combine.lean.',flush=True)
subprocess.run(['lean','-o',str(build/'Combine.olean'),'Combine.lean'],env=env,cwd=root,check=True)
print('PASS currentBounds, exactOfCompleteBook, exactOfRemaining')
