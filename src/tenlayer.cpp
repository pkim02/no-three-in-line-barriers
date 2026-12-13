// Complete 19- and 20-point layers on the 10-square.
// A 19-point configuration has one deficient row and column. Adjoin
// a dummy row and column, each of capacity one, with no common cell.
// The dummy cells therefore encode the two deficiencies uniquely.
#define SUMMIT_NO_MAIN
#include "summit.cpp"
#include <fstream>
#include <sstream>
using B=Z;
struct Top:Grid<B>{
   int labels[120][2]{},room[22]{},taken[24]{},end=0;
   B lines[22]{},slots=0,a=0,b=0,mark=0;
   unsigned active=0;
   U nodes=0,count=0,reps=0,maximal=0,maxreps=0,exA=0,exB=0;
   int hist[25]{};
   ofstream stream;
   B normal(B u){
      B r=u;for(int g=1;g<8;g++){B t=rotate(u,g);if(better(t,r))r=t;}
      return r;
   }
   B readcsv(string path){
      ifstream f(path);string row;getline(f,row);
      B s=0;
      int i,j;char c;
      while(f>>i>>c>>j){
         if(c!=','||i<0||i>=10||j<0||j>=10)throw invalid_argument("csv");
         s|=bit[index[i+10*j]];
      }
      if(pop(s)!=19)throw invalid_argument("start");
      return s;
   }
   Top(int size,string out,string fileA,string fileB):Grid<B>(10),stream(out){
      mark=readcsv(fileA);a=normal(mark);b=normal(readcsv(fileB));
      if(a==b||!stream)throw logic_error("inputs");
      int axes=(size==19?22:20);
      end=(size==19?120:100);active=(1u<<axes)-1;
      for(int i=0;i<axes;i++)room[i]=i<20?2:1;
      for(int i=0;i<end;i++){
          int u=i<100?x[i]:i<110?i-100:20;
          int v=i<100?y[i]+10:i<110?21:i-100;
          labels[i][0]=u;labels[i][1]=v;
          slots|=B(1)<<i;lines[u]|=B(1)<<i;lines[v]|=B(1)<<i;
      }
   }
   void visit(unsigned live,B free,B s,B allowed,int d){
      ++nodes;
      if(!live){
         ++count;++hist[pop(s&mark)];
         bool can=canonical(s);
         if(can)++reps;
         if(!allowed){
            ++maximal;
            if(can){
               ++maxreps;
               if(s==a)++exA;
               else if(s==b)++exB;
               else print(s,stream);
            }
         }
         return;
      }
      int best=100,w=0;
      for(unsigned l=live;l;l&=l-1){
         int k=__builtin_ctz(l),h=pop(free&lines[k])-room[k];
         if(h<0)return;
         if(h<best)best=h,w=k;
      }
      B avail=free&lines[w];
      while(avail){
         int k=least(avail);B p=unit(avail);avail^=p;
         if(!avail&&room[w]==2)break;
         free^=p;
         unsigned left=live;B next=free;
         for(int q:labels[k])if(!--room[q]){left^=1u<<q;next&=~lines[q];}
         if(k<100){
            B hit=p;for(int i=0;i<d;i++)hit|=line[k][taken[i]];
            taken[d]=k;
            visit(left,next&~hit,s|p,allowed&~hit,d+1);
         }else visit(left,next,s,allowed,d);
         for(int q:labels[k])++room[q];
      }
   }
   void run(){
      double start=clocking();
      visit(active,slots,0,full,0);stream.flush();
      if(!stream)throw runtime_error("write");
      for(int i=0;i<=19;i++)if(hist[i])cout<<"overlap="<<i<<" count="<<hist[i]<<endl;
      cout<<"nodes="<<nodes<<" sets="<<count<<" reps="<<reps<<" maximal="<<maximal<<" maxreps="<<maxreps<<" exceptions="<<exA<<","<<exB<<" sec="<<clocking()-start<<" status=EXHAUSTED"<<endl;
   }
};
int main(int argc,char**argv){
 if(argc!=5||(atoi(argv[1])!=19&&atoi(argv[1])!=20))throw invalid_argument("19 or 20, file, start A, start B");
 Top t(atoi(argv[1]),argv[2],argv[3],argv[4]);t.run();
}
