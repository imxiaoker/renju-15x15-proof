"""Check decoded byte equality and prove a real packed example, outside production directories."""
import hashlib,json,zlib,subprocess,random,time,os
from raw_build import root,formal,lib,ir,write,digest
import plan_parts as pp
from prove_parts import configure
d=root/'run'/'packed-tests'
d.mkdir(exist_ok=True)
write(d/'lakefile.lean','-- Independent tests of packed proof inputs.\n')
job=json.loads((pp.bloblog('I14')/'plan.json').read_bytes())['units'][5]
raw=zlib.decompress((pp.stage_dir('I14')/'P000005.z').read_bytes())
assert digest(raw)==job['sha']
write(d/'jobs.idx',(formal/'data/SolidI14/P000005.idx').read_bytes())
write(d/'jobs.bin',raw)
def pack(x,level=6):
    z=zlib.compressobj(level,zlib.DEFLATED,-15,8,zlib.Z_FIXED)
    return pp.word(len(x))+z.compress(x)+z.flush()
x=pack(raw)
print('input',len(raw),'deflated',len(x),'ratio',round(len(x)/len(raw),5),flush=True)
write(d/'jobs.pack',x)
def run(name,text):
    cfg=json.loads((ir/'SeedPacked.setup.json').read_bytes())
    cfg['name']=name
    path=d/(name+'.setup.json')
    path.write_text(json.dumps(cfg))
    src=d/(name+'.lean')
    src.write_text(text,encoding='utf-8')
    _,env=configure()
    t=time.perf_counter()
    target=d/(name+'.olean')
    subprocess.run(['lean.exe','-M','2300','-j1','--setup',str(path),'-o',str(target),str(src)],env=env,cwd=d,check=True)
    print(name,'seconds',round(time.perf_counter()-t,3),'olean',target.stat().st_size,flush=True)
header="""import Lower.Packed
import Lower.CatalogLanes
namespace Renju.Lower.PackTest
set_option maxHeartbeats 0
"""
test=header
for i,b in enumerate([b'',bytes(range(256)),b'xyz'*50000,random.Random(224).randbytes(88431),raw]):
    write(d/f'{i}.df',pack(b))
    write(d/f'{i}.raw',b)
    test+=f'example : (packed% "{i}.df") = (book% "{i}.raw") := by native_decide\n'
run('PackedExamples',test+'end Renju.Lower.PackTest\n')
run('PackedJob',header+"""def jobs := Catalog.jobs (book% "jobs.idx")
private def data : ByteArray := packed% "jobs.pack"
private theorem ok : jobs.all (LanesParts.run data) = true := by native_decide
theorem done : Parts.Checked jobs := LanesParts.byData ok
#print axioms done
end Renju.Lower.PackTest
""")
