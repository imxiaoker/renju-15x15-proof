"""Build the H35c postorder cut indexer from the pinned replay source.

    python formal/tools/split_h35c.py build
    run/split_h35c.exe [--threshold BYTES] [--base OFFSET] < file.h35c > index.tsv
    python formal/tools/split_h35c.py index FILE.xz [NEXT.xz ...] > index.tsv

Input is one H35c 33 stream with a four- or six-move header. The optional
base is the original absolute byte offset of the payload just after the
input header. Absent --base offsets include the actual input header.

The only cuts are reply children with rank zero and k >= 4. Header-six
roots and all rank-zero k=14 reply children are always emitted. Smaller
cuts require at least --threshold raw bytes after replacing each direct
cut by one byte. Output is postorder, with zero-based half-open intervals.
Only consume the index after exit code zero. Output is untrusted advice.
"""
from __future__ import annotations
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT/"upstream"/"src"/"replay.cpp"
PIN = "1326cab2b64fb6b075ac45449274c916335e8ab4a70dc17e6e0e0c9b82ae9917"
WORK = ROOT/"run"/"split_h35c.cpp"
EXE = ROOT/"run"/("split_h35c.exe" if os.name=="nt" else "split_h35c")
DEFAULT_THRESHOLD = 1 << 20

HEADERS = r"""
#include <iomanip>
#include <limits>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#include <cstdio>
#endif
"""

FIELDS = r"""
    // A snapshot is kept only on the bounded reply recursion stack.
    // saved is the sum of raw_size-1 for disjoint outermost cuts seen
    // so far, frontier counts these cuts. Nested cuts collapse at exit.
    struct Snapshot { size_t begin; U nodes,saved,frontier; };
    U threshold=1048576, origin=0, roots=0, emitted=0;
    U saved=0, frontier=0;
    bool hasOrigin=false;
    size_t rootAt=SIZE_MAX;
    Snapshot snapshot()const {return {at,nodes,saved,frontier};}

    static void boardHex(const Board& b){
        cout<<"0x"<<hex<<setfill('0');
        for(int i=Board::N-1;i>=0;--i)cout<<setw(16)<<b.v[i];
        cout<<dec<<setfill(' ');
    }

    void finishChild(const State& child,int k,const Snapshot& s){
        require(4<=k&&k<=14&&rootAt!=SIZE_MAX&&rootAt<=s.begin,"bad cut context");
        require(s.begin<=at&&s.nodes<=nodes&&s.saved<=saved&&s.frontier<=frontier,
                "nonmonotone cut accounting");
        U raw=at-s.begin;
        require(saved-s.saved<=raw,"cut size underflow");
        U effective=raw-(saved-s.saved);
        if(k!=14&&effective<threshold)return;
        require(at<=numeric_limits<U>::max()-origin,"offset overflow");
        cout<<origin+s.begin<<"\t"<<origin+at<<"\t"<<k<<"\t";
        boardHex(child.b);cout<<"\t";boardHex(child.w);
        cout<<"\t"<<effective<<"\t"<<raw<<"\t"<<nodes-s.nodes
            <<"\t"<<frontier-s.frontier<<"\t"<<origin+rootAt<<"\n";
        ++emitted;
        if(k==14){
            ++roots;
            saved=s.saved;
            frontier=s.frontier;
            rootAt=SIZE_MAX;
        }else{
            require(effective>=1,"empty nonroot cut");
            saved+=effective-1;
            frontier=s.frontier+1;
        }
    }

"""

REPLY = r"""
        // The board here is already in the current orientation, even
        // inside the body of a 250 wrapper. Its own start (if 250) is
        // deliberately captured before read consumes the wrapper.
        if(rank==0&&k>=5){
            if(k==15){
                require(rootAt==SIZE_MAX,"nested six-move roots");
                rootAt=at;
            }
            Snapshot s=snapshot();
            c=read(child,k-1,rank);
            finishChild(child,k-1,s);
        }else c=read(child,k-1,rank);
"""

ROOT_READ = r"""
        if(!hasOrigin)origin=header.size()+1;
        cout<<"begin\tend\tk\tB\tW\teffective_bytes\traw_bytes\tnodes\tchildren\troot_begin\n";
        if(n==6){
            rootAt=at;
            Snapshot s=snapshot();
            read(a,14,0);
            finishChild(a,14,s);
        }else read(a,15,0);
        require(!more()&&at==extent,"unused moves");
        require(rootAt==SIZE_MAX&&frontier==0&&saved==0,"unclosed root");
        require(at<=numeric_limits<U>::max()-origin,"offset overflow");
        cout.flush();
        require(bool(cout),"TSV output failed");
        cerr<<"PASS roots="<<roots<<" rows="<<emitted<<" nodes="<<nodes
            <<" payload_bytes="<<at<<" origin="<<origin<<" threshold="<<threshold<<"\n";
    }
};
"""

MAIN = r"""
int main(int argc,char**argv){
#ifdef _WIN32
    if(_setmode(_fileno(stdin),_O_BINARY)==-1||_setmode(_fileno(stdout),_O_BINARY)==-1)
        return 3;
#endif
    static_assert(sizeof(size_t)>=8,"64-bit stream offsets required");
    ios::sync_with_stdio(false);cin.tie(nullptr);
    try{
        Validator v;
        for(int i=1;i<argc;){
            string key=argv[i++];
            require(i<argc,"missing argument");
            string val=argv[i++];
            require(!val.empty()&&val.find_first_not_of("0123456789")==string::npos,
                    "invalid numeric argument");
            U n=stoull(val);
            if(key=="--threshold"){require(n>0,"zero threshold");v.threshold=n;}
            else if(key=="--base"){v.origin=n;v.hasOrigin=true;}
            else require(false,"usage: split_h35c [--threshold BYTES] [--base OFFSET]");
        }
        geometry();
        v.run();
    }catch(const exception&e){cerr<<"REJECT "<<e.what()<<"\n";return 2;}
}
"""


def generated():
    blob=SOURCE.read_bytes()
    if hashlib.sha256(blob).hexdigest()!=PIN:
        raise ValueError("unexpected upstream replay.cpp SHA-256")
    code=blob.decode("utf-8").replace("\r\n","\n")
    def replace_once(old,new):
        nonlocal code
        if code.count(old)!=1:
            raise ValueError(f"upstream injection point changed: {old!r}")
        code=code.replace(old,new)
    replace_once("#include <algorithm>",HEADERS+"\n#include <algorithm>")
    start=code.index("    // Optional post-check index")
    stop=code.index("    // The replay cursor",start)
    replace_once(code[start:stop],FIELDS)
    start=code.index("        if(extract&&rank==0")
    stop=code.index("        c.avoid.insert(w);return c;",start)
    replace_once(code[start:stop],REPLY)
    replace_once("--nodes;int saved=extract;extract=0;","--nodes;")
    replace_once("read(reorient(a,t),k,0);extract=saved;return Conditions{};",
                 "read(reorient(a,t),k,0);return Conditions{};")
    replace_once("            path.push_back(p);\n","")
    replace_once('        second=tag!="H35a";modern=tag=="H35c";',
                 '        require(tag=="H35c"&&end==33&&(n==4||n==6),"expected H35c 33 with 4 or 6 moves");\n'
                 '        second=modern=true;')
    stop=code.index('        if(tag!="H35w")read(a,(end-n+1)/2,0);')
    return code[:stop]+ROOT_READ+MAIN


def build(cxx=None):
    compiler=cxx or os.environ.get("CXX") or shutil.which("g++")
    if not compiler and os.name=="nt":
        compiler=r"C:\msys64\ucrt64\bin\g++.exe"
    if not compiler:
        raise RuntimeError("pass --cxx /path/to/g++")
    code=generated()
    WORK.write_bytes(code.encode("utf-8"))
    env=os.environ.copy()
    env["PATH"]=str(Path(compiler).parent)+os.pathsep+env.get("PATH","")
    flags=["-O3","-std=c++17","-DNDEBUG","-Wall","-Wextra"]
    if os.name=="nt":
        flags+=["-static","-static-libgcc","-static-libstdc++"]
    subprocess.run([compiler,*flags,str(WORK),"-o",str(EXE)],env=env,check=True)
    if hashlib.sha256(SOURCE.read_bytes()).hexdigest()!=PIN:
        raise ValueError("upstream changed while compiling")
    print(EXE,file=sys.stderr)


def index(paths,threshold,base):
    """Stream consecutive raw or XZ volumes to one process, emitting TSV."""
    args=[str(EXE),"--threshold",str(threshold)]
    if base is not None:
        args.extend(["--base",str(base)])
    with subprocess.Popen(args,stdin=subprocess.PIPE) as p:
        try:
            with p.stdin:
                for path in paths:
                    op=lzma.open if path.suffix.lower()==".xz" else open
                    with op(path,"rb") as src:
                        shutil.copyfileobj(src,p.stdin,1 << 18)
        except BrokenPipeError:
            if p.wait()==0:
                raise
        except BaseException:
            if p.poll() is None:
                p.terminate()
            raise
        return p.wait()


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    commands=cli.add_subparsers(dest="action",required=True)
    b=commands.add_parser("build")
    b.add_argument("--cxx")
    ix=commands.add_parser("index")
    ix.add_argument("--base",type=int)
    ix.add_argument("--threshold",type=int,default=DEFAULT_THRESHOLD)
    ix.add_argument("paths",nargs="+",type=Path)
    args=cli.parse_args()
    if args.action=="build":
        build(args.cxx)
        return 0
    return index(args.paths,args.threshold,args.base)


if __name__=="__main__":
    raise SystemExit(main())
