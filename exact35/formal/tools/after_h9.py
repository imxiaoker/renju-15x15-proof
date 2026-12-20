"""Check the four sharp first replies against a built Exact module."""
import argparse,os,subprocess
from pathlib import Path
import finish as f

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--upper',type=Path,default=f.formal/'UpperProof')
    cli.add_argument('--replay',action='store_true')
    opts=cli.parse_args()
    upper=f.audited_upper(opts.upper.resolve())
    env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_PATH=os.pathsep.join([str(upper),str(f.lib),str(f.pp.store()/'lib')]))
    log=f.check(f.formal/'AfterH9.lean',f.lib/'AfterH9.olean','AfterH9',env)
    print(log.read_text(encoding='utf-8'),flush=True)
    if opts.replay:
        with (f.pp.BASE/'AfterH9.replay.log').open('wb') as fp:
            subprocess.run(['leanchecker.exe','--fresh','-v','AfterH9'],env=env,cwd=f.formal,stdout=fp,stderr=subprocess.STDOUT,check=True)
        print('leanchecker --fresh -v AfterH9 PASS',flush=True)
if __name__=='__main__':main()
