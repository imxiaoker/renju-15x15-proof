"""Run the final assembly once when every required branch has a receipt."""
import sys,time,subprocess
from pathlib import Path
import plan_parts as pp

def main():
    start=time.time()
    groups=list(pp.selection())
    assert len(groups)==89
    last=None
    while True:
        if (pp.BASE/'pause-finish').exists():return
        done=sum((pp.bloblog(q)/'All.passed').exists() for q in groups)
        if last!=done:
            print(time.strftime('%Y-%m-%d %H:%M:%S'),done,'of',len(groups),'merged',flush=True)
            last=done
        if done==len(groups) and (pp.root/'run/Local01/All.summary.json').is_file():break
        time.sleep(60)
    print('Rechecking all files and assembling the proof',flush=True)
    subprocess.run([sys.executable,'-B','-u',str(Path(__file__).with_name('finish.py')),*sys.argv[1:]],cwd=pp.root,check=True)
    print('Final check passed',time.strftime('%Y-%m-%d %H:%M:%S'),round(time.time()-start,1),'s since monitor start')
if __name__=='__main__':main()
