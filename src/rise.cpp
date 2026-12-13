// Given the remaining candidates, find actual paths reaching larger
// sets or sets higher up to square symmetry with the same cardinality.
// The path format uses integers y*n+x followed by -1 for a net gain
// or -(2+g) for a lexicographic ascent under symmetry g.
#define SUMMIT_NO_MAIN
#include "summit.cpp"
#include <sstream>
template<class B>struct Rise:Grid<B>{
 using Grid<B>::n;using Grid<B>::N;using Grid<B>::D;using Grid<B>::bit;using Grid<B>::line;
 using Grid<B>::image;using Grid<B>::full;using Grid<B>::x;using Grid<B>::y;
 vector<B> states;
 vector<int> hashidx,base,prev;
 int size=0,checked=0,lim=0;U hmask=0;
 int longest=0,worst=0;
 U visits=0,count=0,won=0,miss=0,gain=0,lex=0,moves=0;
 double start=clocking(),last=0;
 Rise(int n,int limit):Grid<B>(n),lim(limit){
    if(lim<1||lim>5000000)throw invalid_argument("size limit");
    int z=1;while(z<3*lim)z*=2;
    hashidx.resize(z,-1);hmask=z-1;
    prev.resize(lim);base.resize(lim);states.resize(lim);
 }
 void clear(){for(int j=0;j<size;j++)hashidx[base[j]]=-1;size=0;checked=0;}
 inline void push(B b,int from){
   if(size>=lim)return;
   U v=U(b);if constexpr(sizeof(B)>8)v^=U(b>>64)*0x9e3779b97f4a7c15ULL;
   v=(v^(v>>21))*0x83d2e09173585109ULL;
   int i=(v>>20)&hmask;
   while(hashidx[i]!=-1){
       if(states[hashidx[i]]==b)return;
       i=(i+1)&hmask;
   }
   states[size]=b;prev[size]=from;base[size]=i;hashidx[i]=size;++size;
 }
 B original;
 vector<int> trace;
 void item(B v){if(!v || (v&(v-1)))throw logic_error("move");int a=least(v);trace.push_back(y[a]*n+x[a]);}
 void route(int i,int g,B p,B q=0){
    trace.clear();
    if(q)++gain;else ++lex;
    {
      int u=i;
      while(prev[u]>=0){
          B a=states[prev[u]],b=states[u];
          item(b&~a);item(a&~b);u=prev[u];
      }
      item(original&~states[u]);
      reverse(trace.begin(),trace.end());item(p);if(q)item(q);trace.push_back(-2-g);
    }
    moves+=trace.size()-1;longest=max(longest,int(trace.size()-1));
 }
 // Find a larger configuration or strict ascent from the s-1 set.
 bool finish(B b,B ok,int j,const int*v,int m){
    if(!ok)return false;
    if(better(b|unit(ok),original)){route(j,0,unit(ok));return true;}
    for(B z=ok;z;){
       int p=least(z);z&=z-1;if(!z)break;
       B tail=z;
       for(int t=0;t<m&&tail;t++)tail&=~line[p][v[t]];
       if(tail){route(j,-1,bit[p],unit(tail));return true;}
    }
    // A conservative shortcut skips symmetry tests on some boards.
    // A negative search outcome is never used as a certificate.
    if(ok==(original&~b))return false;
    for(int g=1;g<8;g++){
       B best=0,p=0;
       for(B t=ok;t;t&=t-1){
           int u=least(t);if(!best||image[g][u]<best)best=image[g][u],p=bit[u];
       }
       for(int t=0;t<m;t++)best|=image[g][v[t]];
       if(better(best,original)){route(j,g,p);return true;}
    }
    return false;
 }
 bool solve(B s){
    clear();++count;original=s;
    B rest=s;
    while(rest){push(s^unit(rest),-1);rest&=rest-1;}
    for(int j=0;j<size;j++){
       ++visits;++checked;
       B b=states[j],one=0,two=0,touch[24]{};
       int v[24],m=0;
       for(B a=b;a;a&=a-1){
           int y=v[m]=least(a);B z=0;
           for(int i=0;i<m;i++){
               B h=line[y][v[i]];
               touch[i]|=h;z|=h;
           }
           touch[m++]=z;two|=one&z;one|=z;
       }
       if(b&one)throw logic_error("unsafe");
       // An outside site is either available now or can be
       // released by deleting one member of its sole blocking pair.
       // With two blocking pairs a single deletion never suffices.
       B ok=full&~(one|b);
       if(finish(b,ok,j,v,m))return true;
       for(int i=m-1;i>=0;i--){
          B a=b^bit[v[i]];
          for(B p=ok|(touch[i]&~two);p;p&=p-1)push(a|unit(p),j);
       }
    }
    return false;
 }
 void report(){
    last=clocking()-start;
    cout<<"n="<<n<<" inputs="<<count<<" ascents="<<lex<<" gains="<<gain<<" left="<<miss<<" nodes="<<visits<<" maxNodes="<<worst<<" steps="<<moves<<" longest="<<longest<<" sec="<<last<<endl;
 }
 void run(string path,string todo,string routes){
    ifstream in(path);ofstream out(todo),seq(routes);
    if(!in||!out||!seq)throw runtime_error("file");
    string ln;
    while(getline(in,ln)){
       istringstream row(ln);int u;B b=0;
       while(row>>u){
          if(u<0||u>=N||b&bit[this->index[u]])throw logic_error("site");
          b|=bit[this->index[u]];
       }
       if(!b)throw logic_error("empty row");
       if(!solve(b)){
          if(size<lim){
             cout<<"BARRIER n="<<n<<" size="<<pop(b)<<" component="<<size<<" mask"<<ln<<endl;
             if(!miss)this->csv(b,todo+".csv");
          }
          out<<ln<<'\n';++miss;
          seq<<"-10\n";
       }else{
          ++won;worst=max(worst,checked);
          for(int i:trace)seq<<i<<' ';
          seq<<'\n';
       }
       if(!(count&1023)&&clocking()-start>last+60)report();
    }
    seq.flush();out.flush();if(!seq||!out)throw runtime_error("writing paths");
    report();cout<<"status="<<(miss?"OPEN":"PASS")<<endl;
 }
};
int main(int argc,char**argv){
 if(argc<6)throw invalid_argument("n budget list pending routes");
 int n=atoi(argv[1]),k=atoi(argv[2]);
 if(n<=8)Rise<U>(n,k).run(argv[3],argv[4],argv[5]);
 else Rise<Z>(n,k).run(argv[3],argv[4],argv[5]);
}
