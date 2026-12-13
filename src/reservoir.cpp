// Project single-site reconfiguration onto the sites outside a fixed
// cap. The projection forgets which old points were deleted, so it can
// add paths. Failure to escape here rules out a genuine path.
// Usage: reservoir n seed.csv slack maxStates [list.txt]
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using W=uint16_t;
using B=uint8_t;
constexpr int N=80,L=2*N,G=N*N,D=32;
static double now(){using namespace chrono;return duration<double>(steady_clock::now().time_since_epoch()).count();}
struct Mask {
 U s[3]{};
 bool has(int i)const{return s[i>>6]>>(i&63)&1;}
 void add(int i){s[i>>6]|=U(1)<<(i&63);}
 int size()const{return __builtin_popcountll(s[0])+__builtin_popcountll(s[1])+__builtin_popcountll(s[2]);}
 int common(const Mask& b)const{return __builtin_popcountll(s[0]&b.s[0])+__builtin_popcountll(s[1]&b.s[1])+__builtin_popcountll(s[2]&b.s[2]);}
};
struct Pair{B a,b;};
struct Site{
 Mask support;
 int n=0,p=0;
 Pair edge[N];
};
struct Key{
 W x[D]{}; // positive site indices in increasing order
 bool operator==(const Key&b)const{return equal(x,x+D,b.x);}
 int size()const{int i=0;while(i<D&&x[i])++i;return i;}
 Key drop(int n,int j)const{
   Key t=*this;for(int i=j;i<n-1;i++)t.x[i]=x[i+1];t.x[n-1]=0;return t;
 }
 Key plus(int n,int p)const{
   Key t=*this;
   int i=n;while(i&&x[i-1]>p){t.x[i]=x[i-1];i--;}
   t.x[i]=p;return t;
 }
};
struct Hash{
 size_t operator()(const Key&k)const{
   U r=0x904bed13;
   for(int j=0;j<D&&k.x[j];++j)r=r*0xd7c24e7124e32697ULL+k.x[j];
   r^=r>>32;r*=0xbea37d85980a1f1bULL;return r^(r>>32);
 }
};
struct Graph{
  int n=0;
  Pair edges[N*D];
  U tests=0;
  void add(const Site&p){
    for(int i=0;i<p.n;i++)edges[n++]=p.edge[i];
  }
  // Test whether the blocking pairs have a vertex cover of size
  // at most k that includes all old sites forced by two outsiders.
  bool feasible(Mask f,int k){
    ++tests;
    int count=f.size();
    if(count>k)return false;
    Mask pack=f,seen{};
    int split=-1;
    for(int i=0;i<n;i++){
       auto [a,b]=edges[i];
       if(f.has(a)||f.has(b))continue;
       if(!pack.has(a)&&!pack.has(b)){
         if(++count>k)return false;
         pack.add(a);pack.add(b);
       }
       if(split<0){
         if(seen.has(a))split=a;
         if(seen.has(b))split=b;
         seen.add(a);seen.add(b);
       }
    }
    if(split<0)return true; // the remaining pairs are disjoint
    Mask del=f;del.add(split);
    if(feasible(del,k))return true;
    // Otherwise retain split, and all its neighbours must go.
    for(int i=0;i<n;i++){
      auto [a,b]=edges[i];if(a==split)f.add(b);if(b==split)f.add(a);
    }
    return feasible(f,k);
  }
};
struct Reservoir{
 int n,m=0,slack,limit,seenSeed[G],old[L];
 int x[G],y[G],nx[G],ny[G];
 Site site[G];
 Graph graph;
 vector<int> pool;
 struct Ref{Mask support;int cost,id;};
 vector<Ref> ranked;
 unordered_set<Key,Hash> seen;
 vector<Key> states;
 U hist[D+1]{},atMin[D+1]{},cross[D+1]{},add[D+1]{};
 U tested=0,probes=0,feasible=0,top=0,larger=0,witnesses=0;
 bool halt=false;
 template<class F>void each(int a,int b,F work){
   int u=x[b]-x[a],v=y[b]-y[a];int g=gcd(abs(u),abs(v));u/=g;v/=g;
   for(int s:{-1,1}){
    int dx=s*u,dy=s*v;
    for(int i=x[a]+dx,j=y[a]+dy;unsigned(i)<unsigned(n)&&unsigned(j)<unsigned(n);i+=dx,j+=dy){
      int z=i+n*j;
      if(z!=b)work(z);
    }
   }
 }
 inline bool col(int p,int q,int r)const{
    return (x[p]-x[r])*(y[q]-y[r])==(x[q]-x[r])*(y[p]-y[r]);
 }
 Reservoir(int side,string path,int b,int maxStates):n(side),slack(b),limit(maxStates){
    if(n<2||n>N||b<1||b>N||limit<1)throw invalid_argument("parameters");
    fill(seenSeed,seenSeed+G,-1);
    for(int i=0;i<n*n;i++)x[i]=i%n,y[i]=i/n,site[i].p=i;
    ifstream f(path);string line;if(!getline(f,line)||line!="x,y")throw runtime_error("header");
    while(getline(f,line)){
      int a,b;char c;
      if(!(istringstream(line)>>a>>c>>b)||c!=','||min(a,b)<0||max(a,b)>=n||m>=2*n)throw invalid_argument("csv");
      int p=a+n*b;
      if(seenSeed[p]>=0)throw invalid_argument("duplicates");
      old[m]=p;seenSeed[p]=m++;
    }
    for(int i=1;i<m;i++)for(int j=0;j<i;j++){
       each(old[i],old[j],[&](int p){
         if(seenSeed[p]!=-1)throw invalid_argument("invalid seed");
         auto &r=site[p];
         if(r.support.has(i)||r.support.has(j)||r.n>=N)throw logic_error("not a matching");
         r.support.add(i);r.support.add(j);r.edge[r.n++]={B(i),B(j)};
       });
    }
    for(int p=0;p<n*n;p++)if(seenSeed[p]<0)ranked.push_back({site[p].support,site[p].n,p});
    sort(ranked.begin(),ranked.end(),[](auto a,auto b){return a.cost==b.cost?a.id<b.id:a.cost<b.cost;});
    seen.reserve(min(limit,50000));states.reserve(min(limit,150000));
 }
 void visit(Key k){
    if(!seen.insert(k).second)return;
    states.push_back(k);
    ++hist[k.size()];top=max(top,U(k.size()));
    if(int(states.size())>=limit||k.size()==D)halt=true;
 }
 inline void impose(int p,int q,Mask& f){
    each(p,q,[&](int z){if(seenSeed[z]>=0)f.add(seenSeed[z]);});
 }
 void neighbors(Key a){
   int d=a.size(),k=d+slack;
   graph.n=0;Mask f;
   int idx[D];
   for(int i=0;i<d;i++){
      int p=idx[i]=a.x[i]-1;
      graph.add(site[p]);
      for(int j=0;j<i;j++)impose(p,idx[j],f);
   }
   Mask pack=f;int lb=f.size();
   for(int i=0;i<graph.n;i++){
      auto [u,v]=graph.edges[i];
      if(!pack.has(u)&&!pack.has(v))pack.add(u),pack.add(v),++lb;
   }
   if(lb>k)throw logic_error("unreachable");
   if(d&&lb<=d&&graph.feasible(f,d)){
      if(lb<d&&graph.feasible(f,d-1))larger++;
      if(++witnesses<=3){
         cout<<"reachable-projection-candidate d="<<d<<" values=";
         for(int i=0;i<d;i++)cout<<idx[i]<<",";
         cout<<endl;
      }
   }
   if(d&&lb<k&&graph.feasible(f,k-1)){
      for(int i=0;i<d;i++)visit(a.drop(d,i));
   }else ++atMin[d];
   int j=graph.n;
   for(const auto &r:ranked){
     if(r.cost>k||halt)break;
     ++probes;
     if(lb+r.cost>k+pack.common(r.support))continue;
     int p=r.id;
     bool good=true;
     for(int i=0;i<d&&good;i++){
        if(idx[i]==p)good=false;
        for(int h=0;h<i;h++)if(col(p,idx[i],idx[h])){good=false;break;}
     }
     if(!good)continue;
     Key b=a.plus(d,p+1);
     if(seen.find(b)!=seen.end())continue;
     tested++;
     Mask forced=f;
     for(int i=0;i<d;i++)impose(p,idx[i],forced);
     graph.n=j;graph.add(site[p]);
     if(!graph.feasible(forced,k))continue;
     add[d]++;
     visit(b);
   }
 }
 void run(string output){
   double start=now();
   visit({});
   for(size_t i=0;i<states.size()&&!halt;i++){
      neighbors(states[i]);
      if((i&262143)==262143)cout<<"progress visited="<<i+1<<" total="<<states.size()<<" peak="<<top<<" sec="<<now()-start<<endl;
   }
   if(output.size()&&!halt){
      ofstream f(output);f.exceptions(ios::badbit|ios::failbit);if(!f)throw runtime_error("write");
      for(auto &a:states){f<<a.size();for(int u:a.x)if(u)f<<' '<<u-1;f<<'\n';}
   }
   for(int i=0;i<=int(top);i++)
     cout<<"depth="<<i<<" count="<<hist[i]<<" tight="<<atMin[i]<<" add="<<add[i]<<endl;
   cout<<"n="<<n<<" old="<<m<<" slack="<<slack<<" min="<<m-slack<<" peak="<<top<<" states="<<states.size()<<" probes="<<probes<<" tested="<<tested<<" calls="<<graph.tests<<" equalOrLarger="<<witnesses<<" larger="<<larger<<" sec="<<now()-start<<" status="<<(halt?"CUTOFF":"EXHAUSTED")<<endl;
 }
};
int main(int argc,char**argv){
 if(argc<5){cerr<<"reservoir n seed.csv slack limit [projection.txt]\n";return 1;}
 auto s=new Reservoir(atoi(argv[1]),argv[2],atoi(argv[3]),atoi(argv[4]));
 s->run(argc>5?argv[5]:"");delete s;
}
