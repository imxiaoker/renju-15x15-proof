// Independent audit of a fixed non-passing Renju strategy. C++17, GNU libstdc++.
// Input: untrusted moves and edge data only. Neither supplied depths nor scores are used.
// Each path fixes all black stones. At most one white stone has several possible locations.
#include <algorithm>
#include <array>
#include <atomic>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <thread>
#include <vector>
using namespace std;
constexpr int N=225, P=21;
using Set=bitset<N>;
using Count=uint64_t;
int padded(int x){return (x/15+3)*P+3+x%15;}
int square(int p){return (p/P-3)*15+p%P-3;}
string label(int x){return string(1, char('A'+x%15))+to_string(15-x/15);}
void require(bool b,const char* msg){if(!b){cerr<<"FAIL "<<msg<<endl;abort();}}
struct Edge {int w,k;};
struct Entry {int b,def; vector<Edge> special;};
vector<Entry> graph;
void parse(){
    ifstream f("policy.raw",ios::binary);
    vector<unsigned char> raw((istreambuf_iterator<char>(f)),{});
    size_t j=0;
    auto one=[&]()->int{require(j<raw.size(),"truncated byte");return raw[j++];};
    auto child=[&]()->int{
        uint32_t x=0;for(int n=0;n<4;n++)x|=uint32_t(one())<<(8*n);
        require(x<graph.size() || x==0,"bad edge");
        return int(x);
    };
    while(j<raw.size()){
        Entry e;
        e.b=one();one(); // ignore distance
        int n=one(); e.def=child();
        require(graph.empty()?e.b==255:e.b<N,"bad move");
        Set marked;
        while(n--){
            int w=one(),k=child();
            require(w<N&&!marked[w],"bad exception");marked.set(w);
            e.special.push_back({w,k});
        }
        graph.push_back(move(e));
    }
    require(graph.size()>1,"empty strategy");
    cout<<"Entries "<<graph.size()<<endl;
}
struct Window{int start,step;Set cells;};
vector<Window> windows;
vector<int> through[N];
void geometry(){
    for(int i=0;i<N;i++)for(int d:{1,P,P-1,P+1}){
        int a=padded(i),z=a+4*d;
        if(z%P<3||z%P>=18||z/P>=18)continue;
        Window g{a,d,{}};
        for(int k=0;k<5;k++){
            int p=square(a+k*d);
            through[p].push_back(int(windows.size()));g.cells.set(p);
        }
        windows.push_back(g);
    }
    require(windows.size()==572,"geometry");
}
enum {Blank,Black,White,Border};
enum Result{Normal,Win,Foul,Resolve};
struct Grid {
    int cell[P*P];
    Grid(){fill(cell,cell+P*P,Border);for(int i=0;i<N;i++)cell[padded(i)]=Blank;}
    // Scan outward from the newly placed black stone on the padded board.
    // A four/triple through this move can only grow by filling the first gap
    // on one side. If both gaps extend the same consecutive run, count it once.
    Result decide(int a,bool variable=false){
        int fours=0,ng=0,nt=0;
        struct Trial {int gap,group;};
        Trial tests[8];
        bool over=false;
        for(int d:{1,P,P-1,P+1}){
            int l=a-d,h=a+d,r=1;
            while(cell[l]==Black){l-=d;r++;}
            while(cell[h]==Black){h+=d;r++;}
            if(r==5)return Win;
            if(r>5){over=true;continue;}
            int single=-1;bool four=false;
            for(int delta:{-d,d}){
                int gap=delta<0?l:h,opp=delta<0?h:l;
                if(cell[gap]!=Blank)continue;
                int end=gap+delta,num=r;
                while(cell[end]==Black){end+=delta;num++;}
                if(num==4){
                    if(r<4||!four)fours++;
                    four=true;
                }
                // After filling this gap the straight four must have two
                // distinct empty ends, each yielding exactly five on this line.
                if(num==3&&cell[opp]==Blank&&cell[end]==Blank&&
                   cell[opp-delta]!=Black&&cell[end+delta]!=Black){
                    if(r<3||single<0)single=ng++;
                    tests[nt++]={gap,single};
                }
            }
        }
        if(over)return Foul;
        if(variable)return (fours>1||ng>1)?Resolve:Normal;
        if(fours>1)return Foul;
        if(ng<2)return Normal;
        int first=-1;
        for(int j=0;j<nt;j++){
            auto [g,k]=tests[j];
            if(first==k)continue;
            cell[g]=Black;Result z=decide(g);cell[g]=Blank;
            if(z==Normal){
                if(first>=0)return Foul;
                first=k;
            }
        }
        return Normal;
    }
};
struct Root{int w,b,x,id,weight;};
vector<Root> roots;
struct Report{
    array<Count,36> terminal{};
    Count visits=0,resolved=0;
    int maxply()const{
        for(int i=35;i>=1;--i)if(terminal[i])return i;
        return 0;
    }
};
struct Audit:Grid{
    Set empty;
    // Count fixed stones in every segment. Track only relevant segments by
    // pushing when reaching threshold. Pops reverse insertions exactly.
    int totals[3][572]{},active[3][572]{},size[3]{};
    Report out;
    Root root;
    Audit(){empty.set();}
    template<int C> void add(int x){
        empty.reset(x);cell[padded(x)]=C;
        for(int j:through[x])if(++totals[C][j]==(C==White?3:4))active[C][size[C]++]=j;
    }
    template<int C> void pop(int x){
        for(int j:through[x])if(totals[C][j]--==(C==White?3:4))size[C]--;
        cell[padded(x)]=Blank;empty.set(x);
    }
    void fail(const char* msg,int ply,int k){
        cerr<<"H8 "<<label(root.w)<<" "<<label(root.b)<<" "<<label(root.x)
            <<", ply "<<ply<<", entry "<<k<<", "<<msg<<endl;abort();
    }
    bool whiteCanWin(Set X)const{
        // White wins by completing any five-cell segment, overlines included.
        for(int i=0;i<size[White];i++){
            int j=active[White][i];
            if(totals[Black][j]==0&&(totals[White][j]>=4||(X&windows[j].cells).any()))return true;
        }
        return false;
    }
    Set finishes()const{
        Set s;
        for(int i=0;i<size[Black];i++){
            int j=active[Black][i];
            auto& g=windows[j];
            if(totals[White][j]==0&&totals[Black][j]==4&&
               cell[g.start-g.step]!=Black&&cell[g.start+5*g.step]!=Black)
                s|=g.cells&empty;
        }
        return s;
    }
    void immediate(Set X,Set Y,int ply,int k){
        // Y is the next white stone. If X exists, x and y must be distinct.
        auto pairs=X.none()?Y.count():X.count()*Y.count()-(X&Y).count();
        if(!pairs)return;
        Set f=finishes();
        // White cannot occupy all winning points with these one or two stones.
        bool ok=f.count()>=3;
        if(f.count()==2){
            int a=int(f._Find_first()),b=int(f._Find_next(a));
            ok=!( (X[a]&&Y[b]) || (X[b]&&Y[a]) );
        }
        if(f.count()==1)ok=(f&(X|Y)).none();
        if(!ok)fail("no guaranteed exact five",ply,k);
        out.terminal[ply+2]+=pairs;
    }
    // X empty means no floating stone. Otherwise EXACTLY ONE extra White stone
    // is located at x, for every x in X. No pass and no free white reply omitted.
    void visit(int k,int ply,Set X){
        out.visits++;
        const Entry& e=graph[k];int b=e.b,a=padded(b);
        if(ply>35||!empty[b]||X[b])fail("bound exceeded or collision",ply,k);
        add<Black>(b);
        Result r=decide(a,X.any());
        if(r==Win){
            out.terminal[ply]+=max<size_t>(1,X.count());
            pop<Black>(b);return;
        }
        if(r==Foul)fail("forbidden",ply,k);
        if(r==Resolve){
            // Only geometry is used for skipping recursion, never the legality
            // of a hypothetical extension before placing x. A white stone may
            // change whether an apparent three is live. Test every x here.
            for(size_t x=X._Find_first();x<N;x=X._Find_next(x)){
                int u=padded(int(x));cell[u]=White;
                if(decide(a)!=Normal)fail("forbidden with actual white stone",ply,k);
                cell[u]=Blank;out.resolved++;
            }
        }
        if(ply>=35)fail("not finished by ply 35",ply,k);
        if(whiteCanWin(X))fail("white can win first",ply,k);
        Set rest=empty,finish;
        for(auto [w,j]:e.special){
            if(!empty[w])continue;
            rest.reset(w);
            if(!j){finish.set(w);continue;}
            Set prev=X;prev.reset(w);
            if(X.any()&&prev.none())continue;
            add<White>(w);visit(j,ply+2,prev);pop<White>(w);
        }
        if(!e.def)finish|=rest;
        if(finish.any())immediate(X,finish,ply,k);
        if(e.def&&rest.any()){
            if(X.none())visit(e.def,ply+2,rest);
            else {
                // Two independent choices: fix the smaller domain, preserve
                // the other one, exclude overlaps. No position cache is used.
                if(X.count()>rest.count())swap(X,rest);
                for(size_t x=X._Find_first();x<N;x=X._Find_next(x)){
                    Set next=rest;next.reset(x);if(next.none())continue;
                    add<White>(int(x));visit(e.def,ply+2,next);pop<White>(int(x));
                }
            }
        }
        pop<Black>(b);
    }
    Report check(Root q){
        root=q;
        add<Black>(112);add<White>(q.w);add<Black>(q.b);add<White>(q.x);
        visit(q.id,5,{});
        require(out.maxply()>0,"empty subtree");return out;
    }
};
void inputs(){
    ifstream f("start.txt");
    int w,b,m;
    bool done[8][8]{};
    int count=0;
    while(f>>w>>b>>m){
        require(w>=0&&w<N&&w!=112&&b>=0&&b<N&&b!=w&&b!=112,"invalid start");
        int a=abs(w/15-7),c=abs(w%15-7);
        if(a>c)swap(a,c);
        require(!done[a][c]&&m==((a==0||a==c)?4:8),"orbit multiplicity");
        done[a][c]=true;count+=m;
        for(int x=0;x<N;x++){
            int k=-1;f>>k;
            if(x==112||x==b||x==w){require(!k,"blocked root");continue;}
            require(k>0&&size_t(k)<graph.size(),"missing white 4");
            roots.push_back({w,b,x,k,m});
        }
    }
    require(count==224&&roots.size()==7770,"root coverage");
}
int main(int argc,char** argv){
    geometry();parse();inputs();
    vector<Report> results(roots.size());
    atomic<int> next{0},done{0};
    int jobs=argc>1?stoi(argv[1]):3;
    require(jobs>=1&&jobs<=8,"choose 1 to 8 threads");
    vector<thread> tasks;
    for(int t=0;t<jobs;t++)tasks.emplace_back([&]{
        while(true){
            int i=next++;
            if(size_t(i)>=roots.size())break;
            results[i]=Audit().check(roots[i]);
            int n=++done;
            if(n%500==0)cout<<"Checked "<<n<<" representative starts"<<endl;
        }
    });
    for(auto& t:tasks)t.join();
    Count visits=0,resolved=0,total=0;
    array<Count,36> end{};
    int maxdepth=0,reps35=0,actual35=0;
    for(size_t i=0;i<results.size();i++){
        auto& r=results[i];auto& p=roots[i];
        for(int j=0;j<=35;j++)end[j]+=r.terminal[j]*p.weight;
        visits+=r.visits;resolved+=r.resolved;
        int d=r.maxply();
        if(d==35){reps35++;actual35+=p.weight;}
        maxdepth=max(maxdepth,d);
        if(i%222==221){
            cout<<"H8 "<<label(p.w)<<" "<<label(p.b)<<" copies "<<p.weight
                <<" white4 222 max "<<maxdepth<<endl;
            maxdepth=0;
        }
    }
    for(int j=5;j<=35;j+=2){cout<<"Ply "<<j<<" finished "<<end[j]<<endl;total+=end[j];}
    cout<<"Terminal histories "<<total<<" grouped visits "<<visits<<" separate foul checks "<<resolved<<endl;
    cout<<"White 4 starts reaching 35: representatives "<<reps35<<" physical "<<actual35<<endl;
    require(total>0&&end[35]>0,"strategy max differs");
    cout<<"PASS all 35 orbits, 7770 representative starts, 49728 physical starts, max 35"<<endl;
    return 0;
}
