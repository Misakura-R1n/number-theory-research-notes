#include "csp_seed.hpp"
#include <cstdlib>
struct Option{int D,g,slack;};
struct CSP{
    int r,k,goal;int ri[15],ti[4],P[4][4]{};int pairmask[15][15]{},oldTT[15]{};
    int d[17]{};std::vector<Option> options[15];int tt[6],ta[6],tb[6],np=0;
    uint16_t clashes[15][16][15]{};int confbudget=0;long long nodes=0,branches=0,maxnodes;
    bool unknown=false;std::vector<Option> current;
    CSP(const Seed& B,Bits R,long long limit):maxnodes(limit){
        int q=0;for(Bits v=R;v;v&=v-1)ri[q++]=std::countr_zero(v);r=q;q=0;
        for(Bits v=(all^R);v;v&=v-1)ti[q++]=std::countr_zero(v);k=q;
        goal=169-r-r*(r-1)/2-r*k;
        for(int i=0;i<r;i++)d[i]=B.degree[ri[i]];
        for(int i=0;i<k;i++)d[r+i]=B.degree[ti[i]];
        for(int x=0;x<k;x++)for(int y=x+1;y<k;y++){
            ta[np]=x;tb[np]=y;P[x][y]=P[y][x]=np;
            auto m=B.links[ti[x]][ti[y]];
            for(int i=0;i<r;i++)if(m>>ri[i]&1)oldTT[i]|=1<<np;
            ++np;
        }
        for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)for(int x=0;x<k;x++)
            if(B.links[ri[i]][ri[j]]>>ti[x]&1){pairmask[i][j]|=1<<x;pairmask[j][i]|=1<<x;}
        for(int x=0;x<k;x++)for(int y=x+1;y<k;y++)for(int z=y+1;z<k;z++)
            if(B.links[ti[x]][ti[y]]>>ti[z]&1)ttTriple.push_back((1<<P[x][y])|(1<<P[x][z])|(1<<P[y][z]));
    }
    std::vector<int> ttTriple;
    bool assign(std::array<uint16_t,15> dom,int sumtt){
        if(++nodes>maxnodes){unknown=true;return true;}
        // Iterate necessary conflict lower bounds to a fixed point.
        while(true){
            bool changed=false;int bound2=0,left=0,who=-1,best=100;
            for(int i=0;i<r;i++){
                if(!dom[i])return false;int bestscore=-1000;
                unsigned keep=dom[i];
                for(unsigned f=dom[i];f;f&=f-1){
                    int a=std::countr_zero(f),must=0;
                    for(int j=0;j<r;j++)if(j!=i && !(dom[j]&~clashes[i][a][j]))++must;
                    auto opt=options[i][a];
                    if(must>opt.slack){keep&=~(1u<<a);continue;}
                    bestscore=std::max(bestscore,2*opt.g-must);
                }
                if(!keep)return false;
                if(keep!=dom[i]){changed=true;dom[i]=keep;}
                bound2+=bestscore;
                int choices=std::popcount(keep);
                if(choices>1){++left;if(choices<best){best=choices;who=i;}}
            }
            if(bound2<2*(goal-sumtt))return false;
            if(changed)continue;
            if(!left)return true;
            for(unsigned p=dom[who];p;p&=p-1){
                auto next=dom;next[who]=1u<<std::countr_zero(p);
                if(assign(next,sumtt))return true;
            }
            return false;
        }
    }
    bool pattern(int sumtt){
        for(int m:ttTriple){
            int sum=0;for(unsigned f=m;f;f&=f-1)sum+=tt[std::countr_zero(f)];
            if(sum>4)return false;
        }
        std::array<uint16_t,15> dom{};int simple=0;
        for(int i=0;i<r;i++){
            auto& opts=options[i];opts.clear();int maxg=-100;
            for(int D=0;D<(1<<k);D++){
                if(std::popcount((unsigned)D)<72-d[i])continue;
                unsigned zero=0;bool ok=true;
                for(unsigned e=oldTT[i];e&&ok;e&=e-1){
                    int p=std::countr_zero(e),x=ta[p],y=tb[p];
                    if((D>>x&1)&&(D>>y&1)){if(tt[p]>0)ok=false;}
                    else if(tt[p]==2){if(D>>x&1)zero|=1u<<y;if(D>>y&1)zero|=1u<<x;}
                }
                if(!ok)continue;int g=std::popcount((unsigned)D)-std::popcount(zero);
                if(d[i]-72+g<0)continue;
                opts.push_back({D,g,d[i]-72+g});maxg=std::max(maxg,g);
            }
            if(opts.empty())return false;simple+=maxg;
            std::sort(opts.begin(),opts.end(),[](auto a,auto b){return a.g>b.g;});
            dom[i]=(1u<<opts.size())-1;
        }
        if(simple<goal-sumtt)return false;
        for(int i=0;i<r;i++)for(int j=i+1;j<r;j++){
            for(int a=0;a<(int)options[i].size();a++)clashes[i][a][j]=0;
            for(int b=0;b<(int)options[j].size();b++)clashes[j][b][i]=0;
            for(int a=0;a<(int)options[i].size();a++)for(int b=0;b<(int)options[j].size();b++)
                if(options[i][a].D & options[j][b].D & pairmask[i][j]){
                    clashes[i][a][j]|=1u<<b;clashes[j][b][i]|=1u<<a;
                }
        }
        ++branches;return assign(dom,sumtt);
    }
    bool subsets(int i,int sum){
        if(i==np)return pattern(sum);
        for(int v=0;v<=2;v++){tt[i]=v;if(subsets(i+1,sum+v))return true;}
        return false;
    }
};
int main(int argc,char**v){
    if(argc<7)return 2;int k=std::stoi(v[2]),first=std::stoi(v[3]),num=std::stoi(v[4]),limit=std::stoi(v[5]),take=std::stoi(v[6]);
    std::string stem="csp-"+std::to_string(17-k)+"-"+std::to_string(first)+"-"+std::to_string(num);
    std::ofstream pending(stem+"-pending.txt"), trace(stem+"-rows.bin",std::ios::binary);
    std::ifstream in(v[1]);long long n=0,unsat=0,sat=0,unknown=0,branches=0,nodes=0;
    std::vector<Triple> tris;for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)for(int z=j+1;z<17;z++)tris.push_back({i,j,z});
    std::string s;int i=-1;
    while(in>>s){++i;if(i<first)continue;if(i>=first+num)break;auto b=parse(s,tris);
        int done=0;for(Bits t=0;t<=all;t++)if(std::popcount(t)==k){
            if(take>0&&done++>=take)break;
            CSP c(b,all^t,limit);bool test=c.subsets(0,0);++n;nodes+=c.nodes;branches+=c.branches;
            if(!test){++unsat;trace.put(0);}else if(c.unknown){++unknown;trace.put(2);pending<<i<<" "<<t<<" limit\n";}else{++sat;trace.put(1);pending<<i<<" "<<t<<" possible\n";}
        }
    }
    std::cout<<"searched "<<n<<" UNSAT "<<unsat<<" relaxed feasible "<<sat<<" unknown "<<unknown<<" nodes "<<nodes<<" TT patterns "<<branches<<"\n";
}
