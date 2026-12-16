#define main strategy_main
#include "audit.cpp"
#undef main
#include <random>
#include <numeric>
extern "C" int trial78(const unsigned char*,int,unsigned char*);
int ix(string p){return p[0]-'A'+15*(15-stoi(p.substr(1)));}
int main(){
    // Separate smoke tests of our line-based routine including a false three.
    auto test=[](initializer_list<string> B,initializer_list<string> W,int result){
        Grid s;
        for(auto p:B)s.cell[padded(ix(p))]=Black;
        for(auto p:W)s.cell[padded(ix(p))]=White;
        s.cell[padded(112)]=Black;
        require(s.decide(padded(112))==result,"direct trial");
    };
    test({"G8","I8","H7","H9"},{},Foul);
    test({"G8","I8","H7","H9"},{"F8","J8"},Normal);
    test({"E8","F8","G8","H9","H10","H11"},{},Foul);
    test({"E8","F8","G8"},{},Normal);
    test({"E8","F8","G8","I8","J8"},{},Foul);
    test({"E8","F8","G8","I8","J8","H9","H10","H11","H12"},{},Win);
    test({"F8","G8","J8","D8"},{},Foul); // two separate fours on the same line
    test({"G8","I8","H7","H9","F6","F7","F9"},{"K8"},Normal); // F8 is a double-four
    test({"G8","I8","H7","H9","F6","F7"},{"K8"},Foul);
    cout<<"PASS 9 special cases"<<endl;
    // Compare with the project's bitboard referee, outside the standalone run.
    mt19937 gen(351216);
    int trialCount[5]{};
    int cells[225];iota(cells,cells+225,0);
    for(int t=0;t<30000;t++){
        shuffle(cells,cells+225,gen);
        Grid s;unsigned char board[225]{},scratch[676]{};
        int n=gen()%192;
        for(int i=0;i<n;i++){
            int x=cells[i],c=(gen()%100 < 61?Black:White);
            s.cell[padded(x)]=c;board[x]=c;
        }
        for(int j=n;j<n+10;j++){
            int x=cells[j],p=padded(x);
            int actual=trial78(board,x,scratch);require(0<=actual&&actual<5,"bitboard result");
            trialCount[actual]++;
            s.cell[p]=Black;
            auto z=s.decide(p);
            require(z==(actual==0?Normal:actual==1?Win:Foul),"judge mismatch");
            s.cell[p]=Blank;
        }
    }
    cout<<"PASS 300000 comparisons (normal, five, overline, double-four, double-three)";
    for(int n:trialCount){require(n>0,"missing result");cout<<" "<<n;}
    cout<<endl;
}
