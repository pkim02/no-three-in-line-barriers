// Exhaust all full 17 by 17 boards containing at least 16 points from a specified start.
// Split by the first 16 common points, then complete the rows and columns.
// No precalculated endpoint list, symmetry reductions or floating point pruning.
// See docs/nearest17.md for the coverage argument. Build with a C++20 compiler.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <sstream>

namespace {
using Bits = std::uint64_t;
using Columns = std::uint32_t;
constexpr int N=17, H=N*N, P=32, U=16;
constexpr Columns allcols=(1U<<N)-1;
struct Board {
    Bits words[5]{};
    void put(int p) { words[p/64]|=Bits(1)<<(p%64); }
    void erase(int p) { words[p/64]&=~(Bits(1)<<(p%64)); }
    bool has(int p) const {return words[p/64]>>(p%64)&1U;}
    Board operator|(const Board& b) const {
        Board c;
        for(int i=0;i<5;++i)c.words[i]=words[i]|b.words[i];
        return c;
    }
    Board excluding(const Board& b) const {
        Board c;
        for(int i=0;i<5;++i)c.words[i]=words[i]&~b.words[i];
        return c;
    }
    template<int y>
    Columns row()const{
        constexpr int w=y*N/64;
        constexpr int shift=y*N%64;
        Bits r=words[w]>>shift;
        if constexpr(shift+N>64) r|=words[w+1]<<(64-shift);
        return Columns(r)&allcols;
    }
    template<int i=0> void unpack(Columns* a)const {
        a[i]=row<i>();
        if constexpr(i+1<N)unpack<i+1>(a);
    }
};
int x(int p) {return p%N;}
int y(int p) {return p/N;}
bool line(int p,int q,int r) {
    return (x(p)-x(q))*(y(p)-y(r))==(y(p)-y(q))*(x(p)-x(r));
}
int original[P];
int selected[2*N];
Board original_set;
int taken[2*N];
Board ban[H][H];
Board block[H][4][256];
std::uint64_t visited[2*N+1], prefixes=0, solutions=0;
Columns required_prefix=0;
void load(const char* file){
    std::ifstream in(file);
    std::string s;
    if(!std::getline(in,s)||s!="x,y")throw std::runtime_error("header");
    int i=0;
    while(std::getline(in,s)){
        std::istringstream t(s);
        int a,b;
        char c;
        if(!(t>>a>>c>>b)||c!=','||a<0||b<0||a>=N||b>=N||i>=P)
            throw std::runtime_error("point");
        int p=a+N*b;
        if(original_set.has(p))throw std::runtime_error("repeated point");
        original_set.put(p);
        for(int j=0;j<i;++j)for(int k=0;k<j;++k)
            if(line(original[j],original[k],p))throw std::runtime_error("triple in input");
        original[i++]=p;
    }
    if(!in.eof())throw std::runtime_error("failed read");
    if(i!=P)throw std::runtime_error("start size");
    for(int p=0;p<H;++p){
        // Each entry removes one whole line through distinct points p and q.
        for(int q=0;q<H;++q)if(p!=q)
            for(int r=0;r<H;++r)if(line(p,q,r))ban[p][q].put(r);
        // Cache unions of those lines over each of four groups of eight start points.
        for(int g=0;g<4;++g)
          for(unsigned a=1;a<256;++a)
            block[p][g][a]=block[p][g][a&(a-1)] | ban[p][original[8*g+std::countr_zero(a)]];
    }
}
inline Board start_cuts(int p,Columns old){
    return block[p][0][old&255]|block[p][1][(old>>8)&255]|
           block[p][2][(old>>16)&255]|block[p][3][old>>24];
}
void report(){
    ++solutions;
    int common=0;
    Board answer{};
    for(int i=0;i<2*N;++i){
        const int p=selected[i];
        if(answer.has(p))throw std::runtime_error("duplicate");
        answer.put(p);
        common+=original_set.has(p);
        for(int j=0;j<i;++j)for(int k=0;k<j;++k)
            if(line(p,selected[j],selected[k]))throw std::runtime_error("invalid result");
    }
    std::cout<<"solution overlap "<<common<<" flat";
    for(int p=0;p<H;++p)if(answer.has(p))std::cout<<" "<<p;
    std::cout<<std::endl;
}
void complete(Board open,int count,Columns fixed){
    ++visited[count];
    if(count==2*N){report();return;}
    Columns rows[N];
    open.unpack(rows);
    // taken[0..16] counts selected points per row. The next 17 count columns.
    // A line with two selected points has no open sites, by construction.
    int best=2*N, line_id=-1;
    // Column masks recording at least one or at least two open sites.
    Columns one=0,two=0;
    for(int i=0;i<N;++i){
        Columns r=rows[i];
        int t=taken[i]+std::popcount(r);
        if(t<2)return;
        if(taken[i]<2&&t<best){best=t;line_id=i;}
        two|=one&r;
        one|=r;
    }
    for(int j=0;j<N;++j){
        int k=taken[j+N];
        if(k==2)continue;
        if(!(((k==1)?one:two)>>j&1U))return;
    }
    // Reconstruct columns only if needed to find a better branching line.
    if(best>2){
        Columns cols[N]{};
        for(int i=0;i<N;++i){
            for(Columns r=rows[i];r;r&=r-1)cols[std::countr_zero(r)]|=1U<<i;
        }
        for(int j=0;j<N;++j)if(taken[N+j]<2){
            int t=taken[N+j]+std::popcount(cols[j]);
            if(t<best){best=t;line_id=N+j;}
        }
    }
    // With h selected sites and k open sites, any completion needs 2-h of the k.
    // Its first such site has one of k-(2-h)+1 = best-1 possible ranks.
    int left=best-1;
    for(int j=0;j<N&&left;++j){
        int p=line_id<N?N*line_id+j:N*j+line_id-N;
        if(!open.has(p))continue;
        --left;
        // Each earlier branch has already covered completions using its site.
        open.erase(p);
        Board cut=start_cuts(p,fixed);
        for(int i=U;i<count;++i)cut=cut|ban[p][selected[i]];
        selected[count]=p;
        ++taken[y(p)];++taken[N+x(p)];
        complete(open.excluding(cut),count+1,fixed);
        --taken[y(p)];--taken[N+x(p)];
    }
}
void choose(Board open,int first,int count,Columns fixed){
    if(count==U){
        ++prefixes;
        complete(open,count,fixed);
        return;
    }
    // Include the next common site, excluding every skipped start site.
    // When 16 have been chosen, all later start sites remain possible.
    for(int i=first;i<=P-(U-count);++i){
        const int p=original[i];
        open.erase(p);
        if(required_prefix && !(required_prefix & (1U<<i)))continue;
        selected[count]=p;
        ++taken[y(p)];++taken[N+x(p)];
        choose(open.excluding(start_cuts(p,fixed)),i+1,count+1,fixed|(1U<<i));
        --taken[y(p)];--taken[N+x(p)];
    }
}
}
int main(int argc,char**argv){
    if(argc!=2&&argc!=3)throw std::runtime_error("nearest17 start17.csv [--example]");
    if(argc==3){
        if(std::string(argv[2])!="--example")throw std::runtime_error("unknown flag");
        // One specific prefix shared by the supplied maximum and starting board.
        required_prefix=0x8d4a75c9U;
    }
    const auto start=std::clock();
    load(argv[1]);
    Board open{};
    for(int p=0;p<H;++p)open.put(p);
    choose(open,0,0,0);
    if(prefixes!=(required_prefix?1ULL:601080390ULL))throw std::runtime_error("prefix count");
    std::uint64_t nodes=0;
    for(int j=U;j<=2*N;++j){std::cout<<j<<" "<<visited[j]<<"\n";nodes+=visited[j];}
    std::cout<<"mode="<<(required_prefix?"example":"all")<<" prefixes="<<prefixes
             <<" nodes="<<nodes<<" solutions="<<solutions<<" cpu="<<(std::clock()-start)*1.0/CLOCKS_PER_SEC<<"\n";
}
