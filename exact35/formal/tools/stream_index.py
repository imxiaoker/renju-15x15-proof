"""Index the first verified volumes of a branch while later volumes are in transit.
Only a fully verified input stream with an accepted index receives a checksum.
"""
import concurrent.futures as ft
import argparse,hashlib,lzma,os,subprocess,time
from pathlib import Path
import plan_parts as pp

def wait_for(path):
    while not path.is_file():
        if (pp.BASE/'pause-index').exists():raise RuntimeError('paused')
        time.sleep(8)

def record(q,threshold):
    assert q in pp.selection()
    folder=pp.bloblog(q)
    folder.mkdir(exist_ok=True,parents=True)
    output=folder/f'cuts-{threshold}.tsv'
    stamp=folder/f'cuts-{threshold}.sha256'
    if stamp.exists() and output.exists() and pp.digest(output.read_bytes())==stamp.read_text():
        return
    inputs=pp.volumes(q); row=pp.parts[q]
    wait_for(inputs[0])
    temp=folder/f'cuts-{threshold}.input-{os.getpid()}.tmp'
    start=time.time();raw=hashlib.sha256();length=0
    print(time.strftime('%H:%M:%S'),q,'begin indexing',flush=True)
    with temp.open('xb') as out, (folder/'index.log').open('wb') as log, subprocess.Popen(
        [str(pp.root/'run/split_h35c.exe'),'--threshold',str(threshold)],
        stdin=subprocess.PIPE,stdout=out,stderr=log) as proc:
        with proc.stdin:
            for j,(f,meta) in enumerate(zip(inputs,row['volumes']),1):
                wait_for(f)
                assert f.name==meta['name'] and f.stat().st_size==meta['size']
                assert pp.digest(f.read_bytes())==meta['sha256']
                part=hashlib.sha256();count=0
                with lzma.open(f,'rb') as source:
                    while block:=source.read(1<<20):
                        raw.update(block)
                        part.update(block)
                        count+=len(block)
                        proc.stdin.write(block)
                assert count==meta['raw_size'] and part.hexdigest()==meta['raw_sha256']
                length+=count
                print(f"{time.strftime('%H:%M:%S')} {q} {j}/{len(inputs)} {length} bytes",flush=True)
        if proc.wait()!=0:raise RuntimeError('indexer rejected stream '+q)
    assert length==row['raw_size'] and raw.hexdigest()==row['sha256']
    if output.exists():raise RuntimeError('output already exists '+str(output))
    temp.rename(output)
    pp.atomic(stamp,pp.digest(output.read_bytes()))
    print(f"{time.strftime('%H:%M:%S')} {q} complete {output.stat().st_size} index bytes {round(time.time()-start,1)} s",flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('groups',nargs='+')
    cli.add_argument('--threshold',type=int,default=2048)
    args=cli.parse_args()
    assert 0<len(args.groups)==len(set(args.groups))<=4
    with ft.ThreadPoolExecutor(max_workers=len(args.groups)) as pool:
        fs=[pool.submit(record,q,args.threshold) for q in args.groups]
        for job in ft.as_completed(fs):
            try:job.result()
            except Exception as err:
                print('Error in stream',repr(err),file=__import__('sys').stderr,flush=True)
                raise
