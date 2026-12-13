// Second enumeration of the possible lexicographic obstructions.
// Use y*n+x bit positions throughout and visit complete rows and columns.
// The generator and route search are not linked to this program.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Num=uint64_t;
using Mask=__uint128_t;
void insist(bool flag,const char*msg){if(!flag)throw runtime_error(msg);}
double now_s(){using namespace chrono;return duration<double>(steady_clock::now().time_since_epoch()).count();}
template<class M>int first(M a){
    if constexpr(sizeof(M)==8)return __builtin_ctzll(a);
    else return Num(a)?__builtin_ctzll(Num(a)):64+__builtin_ctzll(Num(a>>64));
}
template<class M> int remove_first(M& a){int i=first(a);a^=M(1)<<i;return i;}
template<class M> int cardinal(M a){
    if constexpr(sizeof(M)==8)return __builtin_popcountll(a);
    else return __builtin_popcountll(Num(a))+__builtin_popcountll(Num(a>>64));
}
template<class M>struct Cells{
    int n;
    int rank[100],cell[100],maps[8][100];
    M square=0,border=0,spot[100];
    Cells(int a):n(a){
        insist(n>=2&&n<=10&&n*n<=8*int(sizeof(M)),"size");
        for(int r=0,k=0;2*r<n;r++)for(int d=r;2*d<n;d++){
            for(int j=0;j<n*n;j++){
                int x=j%n,y=j/n;
                int dx=min(x,n-1-x),dy=min(y,n-1-y);
                if(min(dx,dy)!=r||max(dx,dy)!=d)continue;
                rank[j]=k;cell[k++]=j;
                spot[j]=M(1)<<j;square|=spot[j];if(!r)border|=spot[j];
                for(int z=0;z<8;z++){
                    int u=z%2?y:x,v=z%2?x:y;
                    if(z==2||z==3||z==6||z==7)u=n-u-1;
                    if(z>=4)v=n-v-1;
                    maps[z][j]=v*n+u;
                }
            }
        }
        insist(cardinal(square)==n*n,"priority list");
    }
    // Does a symmetry of this set improve on target?
    bool beats(M s,M t,int g)const{
        M a=0;while(s){int i=remove_first(s);a|=spot[maps[g][i]];}
        M diff=a^t;
        int k=100;while(diff){int i=remove_first(diff);k=min(k,rank[i]);}
        return k<100&&(a&spot[cell[k]]);
    }
    bool canonical(M s)const{
        for(int i=1;i<=7;i++)if(beats(s,s,i))return false;
        return true;
    }
    M read_set(const string& line)const{
        M a=0;int i;istringstream row(line);
        while(row>>i){
            insist(0<=i&&i<n*n&&!(a&spot[i]),"duplicate or outside");
            a|=spot[i];
        }
        insist(row.eof()&&a,"syntax");
        return a;
    }
    void add(M s,int p){
        int x=p%n,y=p/n;
        while(s){
            int a=remove_first(s);
            for(M q=s;q;q&=q-1){
                int b=first(q);
                insist((a%n-x)*(b/n-y)!=(b%n-x)*(a/n-y),"illegal triple");
            }
        }
    }
    void safe(M s){while(s){int i=remove_first(s);add(s,i);}}
};
template<class M>struct Recount:Cells<M>{
    using Cells<M>::n;using Cells<M>::spot;using Cells<M>::square;using Cells<M>::canonical;using Cells<M>::border;using Cells<M>::rank;
    struct Pair{M hits,favourable;};
    Pair data[81][81]{};
    int chosen[20],count=0;
    M axis[20]{};
    vector<M> found;
    Num nodes=0,edges=0,complete=0;
    double start=0,last=0;
    Recount(int a):Cells<M>(a){
        // Step along primitive lattice lines, without a triple table.
        for(int i=0;i<n*n;i++){
            int x=i%n,y=i/n;
            axis[y]|=spot[i];axis[n+x]|=spot[i];
            for(int j=0;j<n*n;j++)if(j!=i){
                int u=j%n-x,v=j/n-y,h=gcd(abs(u),abs(v));u/=h;v/=h;
                Pair& p=data[i][j];
                for(int sign:{-1,1}){
                    int X=x+sign*u,Y=y+sign*v;
                    while(X>=0&&X<n&&Y>=0&&Y<n){
                        int k=n*Y+X;
                        if(k!=j){
                            p.hits|=spot[k];
                            if(rank[k]>max(rank[i],rank[j]))p.favourable|=spot[k];
                        }
                        X+=sign*u;Y+=sign*v;
                    }
                }
            }
        }
    }
    // open sites have zero blockers. Every possible final obstruction
    // must have every site marked: occupied, two blockers, or one whose
    // two endpoints are BOTH preferred to that site.
    struct Record{M taken,open,marked;};
    inline Record put(Record b,int j){
        M cuts=0,good=0;
        auto row=data[j];
        for(int i=0;i<count;i++){
            auto item=row[chosen[i]];cuts|=item.hits;good|=item.favourable;
        }
        b.taken|=spot[j];
        b.marked|=spot[j]|good|(cuts&~b.open);
        b.open&=~(spot[j]|cuts);
        chosen[count++]=j;
        return b;
    }
    void candidate(Record b){
        ++complete;
        if(b.marked==square&&count<2*n&&canonical(b.taken))found.push_back(b.taken);
    }
    // No lexicographic pruning on this part. Visit all legal subsets of
    // the interior, in row-major order, stopping once the set is maximal.
    void interior(Record b,M avail){
        ++nodes;
        if(!b.open){candidate(b);return;}
        while(avail){
            int j=remove_first(avail);
            Record next=put(b,j);
            interior(next,avail&next.open);--count;
        }
    }
    void status(){
       last=now_s()-start;
       cout<<"side="<<n<<" boundary="<<edges<<" interior="<<nodes<<" maximal="<<complete<<" candidates="<<found.size()<<" elapsed="<<last<<endl;
    }
    void outside(Record b,int step){
        if(step==4){
           if(!canonical(b.taken))return;
           ++edges;
           interior(b,b.open&~border);
           if(!(edges&511)&&now_s()-start>last+120)status();
           return;
        }
        int order[]={0,n-1,n,2*n-1};
        M free=b.open&axis[order[step]];
        if(step>=2)free&=~(axis[0]|axis[n-1]);
        outside(b,step+1);
        // We may choose 0, 1 or 2 additional sites on this line.
        // With a selected corner, put automatically blocks any excess.
        while(free){
            int u=remove_first(free);
            auto a=put(b,u);
            outside(a,step+1);
            for(M more=free&a.open;more;more&=more-1){
                auto c=put(a,first(more));
                outside(c,step+1);--count;
            }
            --count;
        }
    }
    void run(string names){
       ifstream f(names);insist(bool(f),"no list");
       start=now_s();
       outside({0,square,0},0);status();
       vector<M> supplied;string row;
       while(getline(f,row))supplied.push_back(this->read_set(row));
       sort(supplied.begin(),supplied.end());sort(found.begin(),found.end());
       insist(found==supplied,"candidate lists differ");
       insist(adjacent_find(found.begin(),found.end())==found.end(),"duplicate");
       cout<<"side="<<n<<" sets="<<found.size()<<" status=PASS"<<endl;
    }
};
template<class M>struct Verify:Cells<M>{
   using Cells<M>::n;using Cells<M>::spot;
   Verify(int side):Cells<M>(side){}
   void run(string folder){
      string line,route;
      vector<M> need,next;
      Num total=0,up=0,better=0,steps=0,firstCount=0;
      int longest=0;
      for(int pass=0;pass<10;pass++){
        string file=folder+"/"+char('a'+pass)+to_string(n);
        ifstream inp(file+".txt"),cert(file+".steps");
        insist(inp&&cert,"missing file");
        size_t j=0;next.clear();
        while(getline(inp,line)){
            insist(bool(getline(cert,route)),"missing path");
            M b=this->read_set(line);
            if(pass)insist(j<need.size()&&need[j]==b,"deferred start");
            else{++firstCount;this->safe(b);}
            ++j;
            if(route=="-10"){next.push_back(b);continue;}
            istringstream a(route);int t=0,k=0;
            M current=b;int s=cardinal(b);
            while(a>>t&&t>=0){
                insist(t<n*n,"move outside square");
                if(!(spot[t]&current))this->add(current,t);
                current^=spot[t];++steps;++k;
                insist(cardinal(current)>=s-2,"floor");
            }
            insist(a&&t<0&&t>=-9,"end marker");
            if(t==-1){insist(cardinal(current)>s,"no gain");++up;}
            else{insist(cardinal(current)==s&&this->beats(current,b,-t-2),"no ascent");++better;}
            string extra;insist(!(a>>extra),"trailing moves");
            longest=max(longest,k);++total;
        }
        insist(!getline(cert,line),"trailing path");
        if(pass)insist(j==need.size(),"lost case");
        need.swap(next);if(need.empty())break;
      }
      insist(need.empty()&&total==firstCount&&up+better==total,"uncovered");
      cout<<"side="<<n<<" starts="<<total<<" larger="<<up<<" better="<<better<<" moves="<<steps<<" longest="<<longest<<" status=PASS"<<endl;
   }
};
#ifndef CHECK_SUMMITS_NO_MAIN
int main(int argc,char**argv){
   if(argc!=4)throw invalid_argument("n recount file OR n verify directory");
   int n=atoi(argv[1]);string mode=argv[2],file=argv[3];
   if(mode=="recount"){
      insist(n<=9,"recount through 9 only");
      if(n<=8)Recount<Num>(n).run(file);else Recount<Mask>(n).run(file);
   }else if(mode=="verify"){
      if(n<=8)Verify<Num>(n).run(file);else Verify<Mask>(n).run(file);
   }else throw invalid_argument("mode");
}
#endif
