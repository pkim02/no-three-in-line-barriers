// Independent enumeration of all 19-point boards by filling rows.
// Force the two deficient lines. Choose their positions up to D4.
// The bit order here is y*n+x, not the searcher's priority index.
#define CHECK_SUMMITS_NO_MAIN
#include "check_summits.cpp"
struct Rows:Cells<Mask>{
    Mask through[100][100]{},axis[20]{};
    int chosen[20],room[20]{},coefficient=0;
    Num nodes=0,sets=0,maximal=0;
    vector<Mask> all,full;
    Rows():Cells<Mask>(10){
        for(int i=0;i<100;i++){
            axis[i/10]|=spot[i];axis[10+i%10]|=spot[i];
            for(int j=0;j<i;j++){
                int a=i%10,b=i/10,u=j%10-a,v=j/10-b;
                int h=gcd(abs(u),abs(v));u/=h;v/=h;
                for(int k=-9;k<=9;k++){
                    int x=a+k*u,y=b+k*v,r=x+10*y;
                    if(x>=0&&x<10&&y>=0&&y<10&&r!=i&&r!=j)
                        through[i][j]|=spot[r];
                }
                through[j][i]=through[i][j];
            }
        }
    }
    Mask canon(Mask b){
        Mask best=b;
        for(int g=1;g<=7;g++)if(beats(b,best,g)){
            best=0;
            for(Mask s=b;s;s&=s-1)best|=spot[maps[g][first(s)]];
        }
        return best;
    }
    Mask one(Mask free,int k,int d){
        for(int i=0;i<d;i++)free&=~through[k][chosen[i]];
        chosen[d]=k;
        return free^spot[k];
    }
    void fill_rows(Mask free,Mask occupied,Mask current,int d,unsigned left){
        ++nodes;
        if(!left){
           sets+=coefficient;
           Mask rep=canon(occupied);all.push_back(rep);
           if(!free){maximal+=coefficient;full.push_back(rep);}
           return;
        }
        int w=-1,best=20;
        for(unsigned q=left;q;q&=q-1){
            int j=__builtin_ctz(q),t=cardinal(current&axis[j])-room[j];
            if(t<0)return;
            if(t<best)w=j,best=t;
        }
        for(int x=10;x<20;x++)if(room[x]&&cardinal(current&axis[x])<room[x])return;
        left^=1u<<w;
        Mask possibilities=current&axis[w];current&=~axis[w];
        while(possibilities){
            int i=remove_first(possibilities),a=10+i%10;
            if(!possibilities&&room[w]==2)break;
            Mask next=one(free,i,d),legal=current&next;
            if(!--room[a])legal&=~axis[a];
            if(room[w]==1)fill_rows(next,occupied|spot[i],legal,d+1,left);
            else{
                for(Mask pairs=possibilities&next;pairs;){
                    int j=remove_first(pairs),b=10+j%10;
                    Mask last=one(next,j,d+1),f=legal&last;
                    if(!--room[b])f&=~axis[b];
                    fill_rows(last,occupied|spot[i]|spot[j],f,d+2,left);
                    ++room[b];
                }
            }
            ++room[a];
        }
    }
    Mask csv(string path){
        ifstream f(path);string text;getline(f,text);
        int x,y;char comma;Mask m=0;
        while(f>>x>>comma>>y){
            insist(comma==','&&x>=0&&x<10&&y>=0&&y<10,"bad coordinate");
            m|=spot[x+10*y];
        }
        insist(cardinal(m)==19,"bad start");
        safe(m);return canon(m);
    }
    void solve(string table,string A,string B){
        double start=now_s();
        for(int x=0;x<5;x++)for(int y=0;y<=x;y++){
            fill(room,room+20,2);room[y]=room[10+x]=1;
            coefficient=x==y?4:8;
            fill_rows(square,0,square,0,1023);
        }
        for(auto q:{&all,&full}){
            sort(q->begin(),q->end());q->erase(unique(q->begin(),q->end()),q->end());
        }
        vector<Mask> table_sets={csv(A),csv(B)};
        ifstream f(table);string ln;
        while(getline(f,ln))table_sets.push_back(read_set(ln));
        sort(table_sets.begin(),table_sets.end());
        insist(table_sets==full,"maximal representatives disagree");
        cout<<"nodes="<<nodes<<" sets="<<sets<<" reps="<<all.size()<<" maximal="<<maximal<<" maxreps="<<full.size()<<" sec="<<now_s()-start<<" status=PASS"<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=4)throw invalid_argument("representatives startA startB");
    Rows().solve(argv[1],argv[2],argv[3]);
}
