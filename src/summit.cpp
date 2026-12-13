// Maxima for a total order of the cells of Q_n.  The minimality proof uses n <= 9.
// Select points in increasing priority index. Every maximal position
// with no upward one-for-one move is tested, up to square isometry.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using Z=__uint128_t;
inline double clocking(){using namespace chrono;return duration<double>(steady_clock::now().time_since_epoch()).count();}
template<class B>inline int least(B x){
 if constexpr(sizeof(B)==8)return __builtin_ctzll(x);
 else return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));
}
template<class B>inline B unit(B x){return x&-x;}
template<class B>inline bool better(B x,B y){return x!=y&&(unit(x^y)&x);}
template<class B>inline int pop(B x){if constexpr(sizeof(B)==8)return __builtin_popcountll(x);else return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
template<class B>struct Grid{
 int n,N,prefix,D;
 static constexpr int L=sizeof(B)*8;
 B full,edge,bit[L],line[L][L]{},image[8][L],low[L];
 int index[L],x[L],y[L];
 Grid(int side):n(side),N(n*n),prefix(4*n-4),D(2*n){
   if(N>L||n<2||n>10)throw logic_error("side");
   full=~B(0)>>(L-N);edge=(B(1)<<prefix)-1;
   vector<tuple<int,int,int,int>> order;
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
     int a=min(i,n-1-i),b=min(j,n-1-j);
     order.emplace_back(min(a,b),max(a,b),j,i);
   }
   sort(order.begin(),order.end());
   for(int i=0;i<N;i++){
      auto [u,v,a,b]=order[i];x[i]=b;y[i]=a;index[b+n*a]=i;
      bit[i]=B(1)<<i;low[i]=bit[i]-1;
   }
   for(int i=0;i<N;i++){
      for(int g=0;g<8;g++){
         int a=x[i],b=y[i];if(g&1)swap(a,b);if(g&2)a=n-1-a;if(g&4)b=n-1-b;
         image[g][i]=bit[index[a+n*b]];
      }
      for(int j=0;j<i;j++)for(int k=0;k<N;k++)if(k!=i&&k!=j&&
          (x[i]-x[k])*(y[j]-y[k])==(y[i]-y[k])*(x[j]-x[k])){
             line[i][j]|=bit[k];line[j][i]|=bit[k];
      }
   }
 }
 B rotate(B s,int g)const{
     B t=0;while(s){t|=image[g][least(s)];s&=s-1;}return t;
 }
 bool canonical(B s)const{
    for(int g=1;g<8;g++)if(better(rotate(s,g),s))return false;
    return true;
 }
 void print(B s,ostream& out){
   while(s){int i=least(s);s&=s-1;out<<' '<<x[i]+n*y[i];}out<<'\n';
 }
 void csv(B s,string path){
   ofstream f(path);f<<"x,y\n";
   while(s){int i=least(s);s&=s-1;f<<x[i]<<','<<y[i]<<'\n';}
 }
};
template<class B>struct Summit:Grid<B>{
 using Grid<B>::n;using Grid<B>::N;using Grid<B>::edge;using Grid<B>::full;using Grid<B>::D;
 using Grid<B>::bit;using Grid<B>::line;using Grid<B>::low;using Grid<B>::canonical;
 int seq[23]{};
 U visits=0,borders=0,used=0,counts[22]{},total=0;
 ofstream out;
 double start,last;
 int first=0,end=-1;
 Summit(int n,string name):Grid<B>(n),out(name){
    if(!out)throw runtime_error("file");
 }
 void inspect(B s,int d){
    if(d>=D||!canonical(s))return;
    ++counts[d];++total;
    this->print(s,out);
 }
 inline B locked(int i,int d)const{
    const B* p=line[i];B w=0;
    for(int j=0;j<d;j++)w|=p[seq[j]];
    return w;
 }
 // f = unchosen sites currently free. w = sites currently blocked
 // exactly once, whose pair contains a less preferred point.
 // They must acquire another blocker. A new selection can hit any
 // particular site at most once since the current set is legal.
 void inside(B s,B f,B w,B a,int d){
   ++visits;
   if(!f){
      if(!w)inspect(s,d);
      return;
   }
   // A skipped free site must receive two blockers later.
   // With at most one remaining candidate this is impossible.
   if((f^a)&&!(a&(a-1)))return;
   while(a){
     int i=least(a);a&=a-1;
     // If i is the last available choice, all other free sites
     // have already been skipped. One point cannot block them twice.
     if(!a&&(f^bit[i]))break;
     B hit=locked(i,d);
     B b=a&~hit;
     // If at most one further choice is left, every earlier
     // free site must receive its first hit now. Later free sites
     // may legitimately get just one hit, from this insertion.
     if(!(b&(b-1))){
        B t=(f&low[i]);
        if(t&~hit)continue;
        if(!b&&(t||(w&~hit)))continue;
     }
     seq[d]=i;
     B next=(f^bit[i])&~hit;
     B weak=(w&~hit)|(f&low[i]&hit);
     if(!b&&(next||weak))continue;
     inside(s|bit[i],next,weak,b,d+1);
   }
 }
 void report(){
   double t=clocking()-start;cout<<"n="<<n<<" borders="<<borders<<" used="<<used<<" nodes="<<visits
             <<" candidates="<<total<<" sec="<<t<<endl;last=t;
 }
 void perimeter(B s,B f,B w,B a,int d){
    // Boundary sites come before interior sites in the order.
    // Thus a noncanonical boundary cannot extend to a canonical set.
    if(canonical(s)){
      int id=borders++;
      if(id>=first&&(end<0||id<end)){
          ++used;
          inside(s,f,w,f&~edge,d);
          if((used&127)==0&&clocking()-start>last+60)report();
      }
    }
    while(a){
       int i=least(a);a&=a-1;
       B hit=locked(i,d);
       seq[d]=i;
       perimeter(s|bit[i],(f^bit[i])&~hit,(w&~hit)|(f&low[i]&hit),a&~hit,d+1);
    }
 }
 void run(int lo,int hi){
    start=clocking();last=0;first=lo;end=hi;
    perimeter(0,full,0,edge,0);
    report();
    for(int i=0;i<D;i++)if(counts[i])cout<<"s="<<i<<" count="<<counts[i]<<endl;
    out.flush();if(!out)throw runtime_error("writing candidate list");
    cout<<"status="<<(first||end>=0?"SLICE":"EXHAUSTED")<<endl;
 }
};
#ifndef SUMMIT_NO_MAIN
int main(int argc,char**argv){
 if(argc<3)throw invalid_argument("n output [first last]");
 int n=atoi(argv[1]),lo=argc>3?atoi(argv[3]):0,hi=argc>4?atoi(argv[4]):-1;
 if(n<=8)Summit<U>(n,argv[2]).run(lo,hi);
 else Summit<Z>(n,argv[2]).run(lo,hi);
}
#endif
