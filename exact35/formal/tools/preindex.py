"""Create a split index while other opening groups are being proved."""
import sys,time
import plan_parts as p
if __name__=='__main__':
    q=sys.argv[1]
    assert q in p.selection() and p.ready(q)
    t=time.time()
    print(time.strftime("%H:%M:%S"),q,"index start",flush=True)
    f=p.index(q,2048)
    print(time.strftime("%H:%M:%S"),q,f.stat().st_size,"bytes",round(time.time()-t,2),"s")
