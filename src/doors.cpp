// Separate computation of reachable families. Equal normalized slopes
// at an outside point generate the constraints. The residual graph is
// solved by repeatedly folding a leaf, or branching on an edge.
// Hashes route lookups only. Every equality test uses the actual sites.
#include <iostream>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <array>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <chrono>
#include <cstdlib>
#include <string>
using namespace std;
using U=uint64_t;
using Small=uint16_t;
constexpr int N=75,X=N*N,S=2*N,R=2*N*N+2*N+1,W=32;
struct Bits{
 U a[3]{};
 void set(int i){a[i/64]|=1ULL<<(i%64);}
 void unset(int i){a[i/64]&=~(1ULL<<(i%64));}
 bool test(int i)const{return a[i/64]>>(i%64)&1;}
 int first()const{return a[0]?__builtin_ctzll(a[0]):a[1]?64+__builtin_ctzll(a[1]):128+__builtin_ctzll(a[2]);}
 bool empty()const{return !(a[0]|a[1]|a[2]);}
 int pop()const{return __builtin_popcountll(a[0])+__builtin_popcountll(a[1])+__builtin_popcountll(a[2]);}
 Bits operator&(Bits b)const{return {a[0]&b.a[0],a[1]&b.a[1],a[2]&b.a[2]};}
 Bits operator|(Bits b)const{return {a[0]|b.a[0],a[1]|b.a[1],a[2]|b.a[2]};}
 Bits operator-(Bits b)const{return {a[0]&~b.a[0],a[1]&~b.a[1],a[2]&~b.a[2]};}
};
struct Edge{uint8_t x,y;};
struct Block{
 Bits support;
 Edge e[N];
 int size=0;
 uint8_t partner[S]{};
 void attach(int i,int j){
   if(i==j||support.test(i)||support.test(j))throw logic_error("seed must be a cap");
   support.set(i);support.set(j);
   partner[i]=j+1;partner[j]=i+1;
   e[size++]={uint8_t(i),uint8_t(j)};
 }
};
struct Table{
 vector<uint32_t> addr,h;
 vector<Small> points;
 int cap;
 Table(int limit){
   addr.reserve(min(limit+1,50000));addr.push_back(0);
   cap=256;h.resize(cap);
 }
 uint32_t hash(const Small*l,int d)const{
   U x=3058227421;
   for(int i=0;i<d;i++)x=(x^l[i])*0xe4e37aed65439f13ULL;
   return (x^(x>>32))&(cap-1);
 }
 unsigned index(const Small*l,int d)const{
   unsigned id=hash(l,d);
   for(;h[id];id=(id+1)&(cap-1)){
     int j=h[id]-1;
     if(int(addr[j+1]-addr[j])==d&&equal(l,l+d,points.begin()+addr[j]))break;
   }
   return id;
 }
 void grow(){
   cap<<=1;h.assign(cap,0);
   for(int i=0;i<size();i++){
     auto q=get(i);h[index(q,dim(i))]=i+1;
   }
 }
 int size()const{return int(addr.size())-1;}
 int dim(int j)const{return addr[j+1]-addr[j];}
 const Small*get(int j)const{return points.data()+addr[j];}
 bool contains(const Small*l,int d)const{return h[index(l,d)];}
 bool add(const Small*l,int d){
    if(10*size()>6*cap)grow();
    unsigned i=index(l,d);
    if(h[i])return false;
    h[i]=size()+1;points.insert(points.end(),l,l+d);addr.push_back(points.size());
    return true;
 }
};
struct Check{
 int n,m=0,slack,limit,n2,old[S]{},order[X]{},num=0;
 int col[X],row[X];
 int delta[2*N][2*N]{};
 bool member[X]{};
 Block rules[X],none;
 Small slope[W][R]{};
 Bits g[S],base;

 vector<int> inverted[4][S];
 int freq[S]{},marks[X]{},stamp=0;
 int sortedCosts[X];
 U calls=0,full=0,tests=0,probes=0,haspeer=0,larger=0,levels[W+1]{};
 int peak=0;
 Table tab;
 bool stop=false;
 double now(){using namespace chrono;return duration<double>(steady_clock::now().time_since_epoch()).count();}
 int dir(int p,int q)const{return delta[N+col[p]-col[q]][N+row[p]-row[q]];}
 Check(int side,string file,int b,int maxstates):n(side),slack(b),limit(maxstates),n2(side*side),tab(limit){
   if(n>N||n<2||b<1||maxstates<1||b>N||maxstates>18000000)throw invalid_argument("arguments");
   for(int i=0;i<n2;i++)row[i]=i/n,col[i]=i%n;
   for(int r=1-n;r<n;r++)for(int s=1-n;s<n;s++)if(r||s){
      int t=gcd(abs(r),abs(s));if(r<0||(!r&&s<0))t=-t;
      delta[N+r][N+s]=(r/t)*2*N+s/t+N;
   }
   string text;ifstream f(file);if(!getline(f,text)||text!="x,y")throw invalid_argument("header");
   while(getline(f,text)){
      int x,y;char c;
      if(!(istringstream(text)>>x>>c>>y)||c!=','||x<0||y<0||x>=n||y>=n||member[x+y*n]||m>=2*n)throw runtime_error("input");
      old[m++]=x+y*n;member[x+y*n]=true;
   }
   int first[R]{},at[R]{};
   for(int p=0;p<n2;p++){
     Block &b=rules[p];
     for(int i=m-1;i>=0;i--){
       if(old[i]==p)continue;
       int k=dir(p,old[i]);
       if(at[k]==p+1)b.attach(i,first[k]);else at[k]=p+1,first[k]=i;
     }
     if(member[p]){if(b.size)throw invalid_argument("noncap seed");continue;}
     order[num++]=p;
     for(int j=0;j<b.size;j++)++freq[b.e[j].x],++freq[b.e[j].y];
   }
   sort(order,order+num,[&](int p,int q){return rules[p].size==rules[q].size?p>q:rules[p].size<rules[q].size;});
   for(int j=0;j<num;j++){
      int p=order[j];auto& r=rules[p];sortedCosts[j]=r.size;
      auto score=[&](Edge e){return freq[e.x]+freq[e.y];};
      sort(r.e,r.e+r.size,[&](Edge a,Edge b){return score(a)<score(b);});
      for(int t=0;t<min(4,r.size);t++){
         auto e=r.e[t];inverted[t][e.x].push_back(p);inverted[t][e.y].push_back(p);
      }
   }
 }
 Bits adj(int v,const Block& add,Bits live)const{
   Bits a=g[v];if(add.partner[v])a.set(int(add.partner[v])-1);
   return a&live;
 }
 // Removing a vertex of degree one is never preferable to deleting
 // its sole neighbor. For an unresolved edge at least one end goes.
 bool cover(Bits live,int k,const Block& add){
   ++calls;
   while(!live.empty()){
      int a=live.first();Bits va=adj(a,add,live);
      if(va.empty()){live.unset(a);continue;}
      if(k<=0)return false;
      int b=va.first();va.unset(b);
      if(!va.empty()){
         Bits vb=adj(b,add,live);vb.unset(a);
         if(!vb.empty()){
           Bits q=live;q.unset(a);
           if(cover(q,k-1,add))return true;
           live.unset(b);--k;continue;
         }
      }
      live.unset(a);live.unset(b);--k;
   }
   return k>=0;
 }
 void enqueue(const Small*x,int z){
    if(!tab.add(x,z))return;
    levels[z]++;peak=max(peak,z);
    if(z>=W||tab.size()>=limit)stop=true;
 }
 void markOld(Small id,Bits& forced)const{
   if(id){forced.set((id&255)-1);if(id>255)forced.set((id>>8)-1);}
 }
 void check(int j){
   int d=tab.dim(j),budget=slack+d;
   Small q[W+1]{},r[W+1]{};
   if(d)copy_n(tab.get(j),d,q);
   // Each normalized line through a currently selected site stores
   // its one or two original sites. 65535 marks a second outsider.
   Bits f;fill(g,g+m,Bits{});base={};
   for(int i=0;i<d;i++){
      int p=q[i];
      auto a=slope[i];fill(a,a+R,0);
      for(int t=0;t<m;t++){
         Small &id=a[dir(p,old[t])];
         id=Small((id<<8)|(t+1));
      }
      for(int t=0;t<d;t++)if(t!=i){
         Small &id=a[dir(p,q[t])];
         if(id==65535)throw logic_error("new collinearity");
         markOld(id,f);id=65535;
      }
      Block& b=rules[p];
      base=base|b.support;
      for(int t=0;t<b.size;t++){
         auto [u,v]=b.e[t];g[u].set(v);g[v].set(u);
      }
   }
   Bits open=base-f,packed=f,rest=open;
   int lb=f.pop();
   while(!rest.empty()){
      int u=rest.first();rest.unset(u);
      Bits e=g[u]&rest;if(e.empty())continue;
      int v=e.first();rest.unset(v);packed.set(u);packed.set(v);++lb;
   }
   if(lb>budget)throw logic_error("membership");
   if(d&&lb<=d&&cover(open,d-f.pop(),none)){haspeer++;if(lb<d&&cover(open,d-1-f.pop(),none))larger++;}
   if(d&&lb<budget&&cover(open,budget-1-f.pop(),none)){
      for(int t=0;t<d;t++){
        copy_n(q,t,r);copy(q+t+1,q+d,r+t);enqueue(r,d-1);
      }
   }
   int spare=budget-lb;
   auto inspect=[&](int p){
     if(stop||marks[p]==stamp)return;
     marks[p]=stamp;
     probes++;
     const Block& b=rules[p];
     if(b.size>budget||b.size>spare+(packed&b.support).pop())return;
     int free=0;
     for(int t=0;t<b.size;t++){
        auto [u,v]=b.e[t];free+=!(packed.test(u)||packed.test(v));
        if(free>spare)return;
     }
     int i=0;
     while(i<d&&q[i]<p)r[i]=q[i],++i;
     if(i<d&&q[i]==p)return;
     r[i]=p;copy(q+i,q+d,r+i+1);
     Bits must=f;
     for(int h=0;h<d;h++){
       Small u=slope[h][dir(p,q[h])];if(u==65535)return;
       markOld(u,must);
     }
     int need=must.pop();if(need>budget)return;
     ++tests;
     if(tab.contains(r,d+1))return;
     ++full;
     if(!cover((base|b.support)-must,budget-need,b))return;
     enqueue(r,d+1);
   };
   ++stamp;
   if(spare>=4){
      for(int i=0;i<num&&sortedCosts[i]<=budget;i++)inspect(order[i]);
   }else{
      for(int i=0;i<num&&sortedCosts[i]<=spare;i++)inspect(order[i]);
      // Among any spare+1 of a new site's disjoint blocker pairs,
      // at least one must touch the current packing.
      for(Bits z=packed;!z.empty();){
        int v=z.first();z.unset(v);
        for(int i=0;i<=spare;i++)for(int p:inverted[i][v])inspect(p);
      }
   }
 }
 void run(string dst){
    double t=now();Small root[1]{};enqueue(root,0);
    for(int i=0;i<tab.size()&&!stop;i++){
       check(i);
       if(i&&!(i%250000))cout<<"checked="<<i<<" states="<<tab.size()<<" peak="<<peak<<" seconds="<<now()-t<<endl;
    }
    if(!stop&&dst.size()){
       ofstream f(dst);f.exceptions(ios::badbit|ios::failbit);if(!f)throw runtime_error("write list");
       for(int i=0;i<tab.size();i++){
          f<<tab.dim(i);for(int x=0;x<tab.dim(i);x++)f<<' '<<tab.get(i)[x];f<<'\n';
       }
       f.close();
    }
    for(int i=0;i<=peak;i++)cout<<"depth="<<i<<" count="<<levels[i]<<'\n';
    cout<<"n="<<n<<" old="<<m<<" slack="<<slack<<" min="<<m-slack<<" peak="<<peak
        <<" states="<<tab.size()<<" probes="<<probes<<" tests="<<tests<<" examined="<<full
        <<" calls="<<calls<<" equalOrLarger="<<haspeer<<" larger="<<larger<<" sec="<<now()-t<<" status="<<(stop?"CUTOFF":"EXHAUSTED")<<endl;
 }
};
int main(int argc,char **argv){
 if(argc<5){cerr<<"doors n file.csv slack maxStates [out.txt]\n";return 1;}
 auto *x=new Check(atoi(argv[1]),argv[2],atoi(argv[3]),atoi(argv[4]));
 x->run(argc>5?argv[5]:"");delete x;
}
