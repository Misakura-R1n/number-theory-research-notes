#include "csp_seed.hpp"
using Domains=std::array<uint16_t,15>;
struct Shape {
    std::array<int8_t,16> gain{};
    std::array<uint16_t,9> viable{};
    int best=-8;
};
struct Templates {
    int k,patterns=1,np=0,ta[6],tb[6],index[4][4]{};
    std::array<std::array<uint16_t,16>,16> compatible{};
    std::vector<std::array<Shape,64>> shapes;
    std::vector<std::array<uint8_t,6>> weight;
    std::vector<int> total;
    Templates(int arity):k(arity){
        for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){index[a][b]=index[b][a]=np;ta[np]=a;tb[np++]=b;patterns*=3;}
        for(int m=0;m<(1<<k);m++)for(int a=0;a<(1<<k);a++)for(int b=0;b<(1<<k);b++)
            if(!(m&a&b))compatible[m][a]|=1u<<b;
        shapes.resize(patterns);weight.resize(patterns);total.resize(patterns);
        for(int p=0;p<patterns;p++){
            int cp=p;
            for(int e=0;e<np;e++){weight[p][e]=cp%3;cp/=3;total[p]+=weight[p][e];}
            for(int through=0;through<(1<<np);through++){
                auto &row=shapes[p][through];
                for(int D=0;D<(1<<k);D++){
                    int zero=0;bool ok=true;
                    for(unsigned bits=through;bits;bits&=bits-1){
                        int e=std::countr_zero(bits),ab=(1<<ta[e])|(1<<tb[e]),both=D&ab;
                        if(!both)continue;
                        if(both==ab&&weight[p][e]>0){ok=false;break;}
                        if(weight[p][e]==2)zero|=ab^both;
                    }
                    if(!ok){row.gain[D]=-8;continue;}
                    int g=std::popcount((unsigned)D)-std::popcount((unsigned)zero);
                    row.gain[D]=g;row.best=std::max(row.best,g);
                    for(int lo=-4;lo<=g;lo++)row.viable[lo+4]|=1u<<D;
                }
            }
        }
    }
};
struct Fast {
    const Templates& data;int r,k,goal,required[15],pattern[15]{},conf[15][15]{};
    int threes[4]{},nthree=0;const Shape* shape[15]{};
    long long nodes=0,checked=0,limit;bool unknown=false;
    Fast(const Seed& G,Bits T,const Templates& templates,long long cutoff):data(templates),limit(cutoff){
        int ti[4]{},ri[15]{};k=0;r=0;
        for(int x=0;x<17;x++)if(T>>x&1)ti[k++]=x;else ri[r++]=x;
        goal=169-r-r*(r-1)/2-r*k;
        for(int i=0;i<r;i++){
            required[i]=72-G.degree[ri[i]];
            for(int e=0;e<data.np;e++)if(G.links[ri[i]][ti[data.ta[e]]]>>ti[data.tb[e]]&1)pattern[i]|=1<<e;
            for(int j=0;j<i;j++)for(int x=0;x<k;x++)if(G.links[ri[i]][ri[j]]>>ti[x]&1)conf[i][j]|=1<<x;
            for(int j=0;j<i;j++)conf[j][i]=conf[i][j];
        }
        for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)for(int c=b+1;c<k;c++)
            if(G.links[ti[a]][ti[b]]>>ti[c]&1)threes[nthree++]=(1<<data.index[a][b])|(1<<data.index[a][c])|(1<<data.index[b][c]);
    }
    bool search(Domains domain,int needed){
        if(++nodes>limit){unknown=true;return true;}
        while(true){
            int upper=0,who=-1,small=17;bool changed=false;
            for(int i=0;i<r;i++){
                uint16_t original=domain[i],kept=original;int maxscore=-700;
                for(unsigned bits=original;bits;bits&=bits-1){
                    int D=std::countr_zero(bits),g=shape[i]->gain[D],budget=g-required[i],cost=0;
                    for(int j=0;j<r;j++)cost+=!(domain[j]&data.compatible[conf[i][j]][D]);
                    if(cost>budget){kept^=1u<<D;continue;}
                    maxscore=std::max(maxscore,2*g-cost);
                }
                if(!kept)return false;upper+=maxscore;
                if(kept!=original){domain[i]=kept;changed=true;}
                int n=std::popcount(kept);
                if(n>1&&n<small){small=n;who=i;}
            }
            if(upper<2*needed)return false;
            if(changed)continue;
            if(who<0)return true;
            for(unsigned opts=domain[who];opts;opts&=opts-1){
                auto child=domain;child[who]=1u<<std::countr_zero(opts);
                if(search(child,needed))return true;
            }
            return false;
        }
    }
    bool solve(){
        for(int p=0;p<data.patterns;p++){
            bool ok=true;
            for(int i=0;i<nthree;i++){
                int count=0;for(unsigned b=threes[i];b;b&=b-1)count+=data.weight[p][std::countr_zero(b)];
                if(count>4){ok=false;break;}
            }
            if(!ok)continue;Domains domain{};int sum=data.total[p];
            for(int i=0;i<r;i++){
                shape[i]=&data.shapes[p][pattern[i]];
                int lo=std::clamp(required[i],-4,4);
                domain[i]=shape[i]->viable[lo+4];
                if(!domain[i]){ok=false;break;}sum+=shape[i]->best;
            }
            if(!ok||sum<goal)continue;++checked;
            if(search(domain,goal-data.total[p]))return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc<7)return 2;int k=std::stoi(argv[1]),start=std::stoi(argv[2]),end=std::stoi(argv[3]),limit=std::stoi(argv[4]);
    std::ifstream seeds("seeds17.txt"),subset(argv[5]);std::string prefix(argv[6]);
    std::ofstream left(prefix+"-remaining.txt"),results(prefix+"-verdicts.bin",std::ios::binary);
    std::vector<Triple> ts;for(int a=0;a<17;a++)for(int b=a+1;b<17;b++)for(int c=b+1;c<17;c++)ts.push_back({a,b,c});
    std::vector<Seed> allSeeds;std::string raw;while(seeds>>raw)allSeeds.push_back(parse(raw,ts));
    long long n=0,ruled=0,relaxed=0,unknown=0,nodes=0,pattern=0,expanded=0;Templates pre(k);
    int id,count,row=-1;Bits T;
    while(subset>>id>>T>>count){
        ++row;if(row<start)continue;if(row>=end)break;Fast c(allSeeds.at(id),T,pre,limit);
        bool b=c.solve();++n;expanded+=count;nodes+=c.nodes;pattern+=c.checked;
        if(!b){++ruled;results.put(0);}
        else if(c.unknown){++unknown;results.put(2);left<<id<<" "<<T<<" "<<count<<" limit\n";}
        else{++relaxed;results.put(1);left<<id<<" "<<T<<" "<<count<<" feasible\n";}
        if(n%25000==0)std::cout<<"progress "<<n<<" / "<<expanded<<", left "<<unknown<<" + "<<relaxed<<std::endl;
    }
    std::cout<<"reps "<<n<<" expanded "<<expanded<<" UNSAT "<<ruled<<" relaxed feasible "<<relaxed<<" unknown "<<unknown<<" nodes "<<nodes<<" TT patterns "<<pattern<<"\n";
}
