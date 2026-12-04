#include "seed16.hpp"
using Domains=std::array<uint16_t,15>;
struct Shape {
    std::array<int8_t,16> gain{};std::array<std::array<int8_t,4>,16> multiplicities{};
    std::array<uint16_t,9> viable{};
    int best=-8;
};
struct Templates {
    int k,patterns=1,np=0,ta[6],tb[6],index[4][4]{};
    std::array<std::array<uint16_t,16>,16> compatible{};
    std::vector<std::array<Shape,64>> shapes;int pi[17][17]{};
    std::vector<std::array<uint8_t,6>> weight;
    std::vector<int> total;
    Templates(int arity):k(arity){
        int pair_id=0;for(int i=0;i<17;i++)for(int j=i+1;j<17;j++){pi[i][j]=pi[j][i]=pair_id++;}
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
                    for(int x=0;x<k;x++)row.multiplicities[D][x]=2*((D>>x)&1)+(!(D>>x&1)&&!(zero>>x&1));
                    row.gain[D]=g;row.best=std::max(row.best,g);
                    for(int lo=-4;lo<=g;lo++)row.viable[lo+4]|=1u<<D;
                }
            }
        }
    }
};
struct Fast {
    const Templates& data;int r,k,goal,required[15],pattern[15]{},conf[15][15]{};
    bool twin[15][15]{};int cpair[15][15]{},edge3[15][15][15]{},outside_goal[4]{},ttstar[4]{},threes[4]{},nthree=0;const Shape* shape[15]{};int ri[15]{},ti[4]{},wt[6]{};std::array<int,16> olddeg{};int oc[16][16]{};std::vector<Triple> hyp;long long leaves=0;std::string witness;
    long long nodes=0,checked=0,limit;bool unknown=false;
    Fast(const Seed& G,Bits T,const Templates& templates,long long cutoff):data(templates),limit(cutoff){
        k=0;r=0;for(int i=0;i<16;i++){olddeg[i]=G.degree[i];for(int j=0;j<16;j++)oc[i][j]=std::popcount(G.links[i][j]);}
        for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int z=j+1;z<16;z++)if(G.links[i][j]>>z&1)hyp.push_back({data.pi[i][j],data.pi[i][z],data.pi[j][z]});
        for(int x=0;x<16;x++)if(T>>x&1)ti[k++]=x;else ri[r++]=x;
        goal=138-r*(r-1)/2-r*k;
        for(int x=0;x<k;x++)outside_goal[x]=68+r-G.degree[ti[x]];
        for(int i=0;i<r;i++){
            required[i]=52+r-G.degree[ri[i]];
            for(int e=0;e<data.np;e++)if(G.links[ri[i]][ti[data.ta[e]]]>>ti[data.tb[e]]&1)pattern[i]|=1<<e;
            for(int j=0;j<i;j++)for(int x=0;x<k;x++)if(G.links[ri[i]][ri[j]]>>ti[x]&1)conf[i][j]|=1<<x;
            for(int j=0;j<i;j++){
                conf[j][i]=conf[i][j];
                cpair[i][j]=cpair[j][i]=std::popcount(G.links[ri[i]][ri[j]]);
                Bits others=all^(1u<<ri[i])^(1u<<ri[j]);bool equal=true;
                for(Bits f=others;f&&equal;f&=f-1){int q=std::countr_zero(f);
                    equal=!(others&(G.links[ri[i]][q]^G.links[ri[j]][q]));}
                twin[i][j]=twin[j][i]=equal;
                for(int z=0;z<j;z++)edge3[z][j][i]=(G.links[ri[j]][ri[i]]>>ri[z])&1;
            }
        }
        for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)for(int c=b+1;c<k;c++)
            if(G.links[ti[a]][ti[b]]>>ti[c]&1)threes[nthree++]=(1<<data.index[a][b])|(1<<data.index[a][c])|(1<<data.index[b][c]);
    }


    using Assign=std::array<int8_t,136>;
    struct ColorProblem {
        std::array<int,136> w0{},w1{};int count=0,redmin=0,redmax=0;
        std::vector<Triple> clauses;Assign result{};
        struct Degree{std::array<int,136> w0{},w1{};int low=0,high=0;};
        std::vector<Degree> stars;
        bool solve(const Assign& previous){
            Assign val=previous;
            while(true){
                bool changed=false;int freq[136]{},to=-1;int min=0,max=0,base=0;
                for(int v=0;v<count;v++){
                    if(val[v]<0){min+=std::min(w0[v],w1[v]);max+=std::max(w0[v],w1[v]);}
                    else {int w=val[v]?w1[v]:w0[v];min+=w;max+=w;base+=w;}
                }
                if(max<redmin||min>redmax)return false;
                int special=-1;
                for(const auto& star:stars){
                    int lo=0,hi=0,best=-1;
                    for(int v=0;v<count;v++){
                        if(val[v]>=0){int n=val[v]?star.w1[v]:star.w0[v];lo+=n;hi+=n;}
                        else{lo+=std::min(star.w0[v],star.w1[v]);hi+=std::max(star.w0[v],star.w1[v]);if(star.w0[v]!=star.w1[v])best=v;}
                    }
                    if(hi<star.low||lo>star.high)return false;
                    if((lo<star.low||hi>star.high)&&best>=0)special=best;
                }
                for(const auto& cls:clauses){
                    bool sat=false;int n=0,last=0;
                    for(int l:cls)if(l){
                        int v=std::abs(l)-1;
                        if(val[v]<0){n++;last=l;}
                        else if(val[v]==(l>0)){sat=true;break;}
                    }
                    if(sat)continue;if(!n)return false;
                    if(n==1){val[std::abs(last)-1]=(last>0);changed=true;}
                    else for(int l:cls)if(l&&val[std::abs(l)-1]<0)++freq[std::abs(l)-1];
                }
                if(changed)continue;
                int best=0;for(int i=0;i<count;i++)if(val[i]<0&&freq[i]>best){to=i;best=freq[i];}
                if(to<0)to=special;
                if(to>=0){val[to]=0;if(solve(val))return true;val[to]=1;return solve(val);}
                std::vector<int> unset;
                for(int v=0;v<count;v++)if(val[v]<0)unset.push_back(v);
                std::array<int8_t,137> dp;dp.fill(-1);dp[base]=0;
                std::vector<std::array<int8_t,137>> history;
                for(int v:unset){
                    std::array<int8_t,137> next;next.fill(-1);
                    for(int j=0;j<=136;j++)if(dp[j]>=0){
                        if(j+w0[v]<=136)next[j+w0[v]]=0;
                        if(j+w1[v]<=136)next[j+w1[v]]=1;
                    }
                    history.push_back(next);dp=next;
                }
                int total=std::max(0,redmin);while(total<=136&&total<=redmax&&dp[total]<0)++total;
                if(total>redmax||total>136)return false;
                for(int j=int(unset.size())-1;j>=0;j--){int v=unset[j];val[v]=history[j][total];total-=val[v]?w1[v]:w0[v];}
                result=val;return true;
            }
        }
    };
    bool orient_and_save(const std::array<int,136>& m,const int roots[],const int par[],const std::vector<Triple>& nae){
        ColorProblem c;int id[136]{},doubles=0,singles=0;
        for(int p=0;p<136;p++)if(m[p]==1&&roots[p]==p)id[p]=c.count++;
        for(int p=0;p<136;p++)if(m[p]==1){++singles;int j=id[roots[p]];if(par[p])++c.w0[j];else ++c.w1[j];}else if(m[p]==2)++doubles;
        c.redmin=69-doubles;c.redmax=singles-c.redmin;
        if(singles+2*doubles!=138)return false;
        std::array<int,16> degree=olddeg;
        for(int i=0;i<r;i++)++degree[ri[i]];
        for(int a=0;a<16;a++)for(int b=a+1;b<16;b++){int v=m[data.pi[a][b]];degree[a]+=v;degree[b]+=v;}
        for(int a=0;a<16;a++){
            if(degree[a]<80)return false;
            for(int b=0;b<a;b++){
                int remain=485-degree[a]-degree[b]+oc[a][b]+m[data.pi[a][b]];
                if(remain>335 || (remain==335&&(degree[a]==80||degree[b]==80)))return false;
            }
            if(degree[a]==80){
                ColorProblem::Degree star;int double_star=0,single_star=0;
                for(int b=0;b<16;b++)if(b!=a){
                    int p=data.pi[a][b];if(m[p]==2)++double_star;
                    if(m[p]==1){int v=id[roots[p]];++single_star;if(par[p])++star.w0[v];else ++star.w1[v];}
                }
                star.low=70-olddeg[a]-double_star;star.high=single_star-star.low;
                if(star.low>star.high)return false;
                if(star.low>0)c.stars.push_back(star);
            }
        }
        for(auto t:nae)for(int desired=0;desired<2;desired++){
            int lits[3]{},n=0;bool taut=false;
            for(int p:t){int x=id[roots[p]]+1;int l=(par[p]^desired)?x:-x;bool have=false;
                for(int j=0;j<n;j++){if(lits[j]==l)have=true;if(lits[j]==-l)taut=true;}
                if(!have)lits[n++]=l;
            }
            if(!taut)c.clauses.push_back({lits[0],lits[1],lits[2]});
        }
        Assign val;val.fill(-1);if(!c.solve(val))return false;
        std::ofstream out(witness);out<<"R";for(int i=0;i<r;i++)out<<" "<<ri[i];out<<"\n";
        for(int j=0;j<136;j++)out<<(m[j]==2?3:m[j]==0?0:((par[j]^c.result[id[roots[j]]])?1:2))<<" ";out<<"\n";
        return true;
    }
    bool colorable(std::array<int,136>& m,int spare) {
        struct Arc{int v,support;};
        std::array<std::vector<Arc>,136> adj;
        std::vector<Triple> nae;
        for(auto t:hyp){
            int i=t[0],j=t[1],k=t[2];
            if(!m[i]||!m[j]||!m[k])continue;
            if(m[i]+m[j]+m[k]>4)throw std::runtime_error("projected old edge");
            if(m[i]+m[j]+m[k]==3){nae.push_back(t);continue;}
            if(m[j]==2)std::swap(i,j);if(m[k]==2)std::swap(i,k);
            adj[j].push_back({k,i});adj[k].push_back({j,i});
        }
        int root[136],par[136]{},parent[136],cause[136],queue[136];
        std::fill(root,root+136,-1);std::vector<int> core;
        auto path=[&](int i){
            while(parent[i]!=i){core.push_back(i);core.push_back(cause[i]);i=parent[i];}core.push_back(i);
        };
        for(int i=0;i<136&&core.empty();i++)if(m[i]==1&&root[i]<0){
            int begin=0,end=0;queue[end++]=i;root[i]=i;parent[i]=i;
            while(begin<end&&core.empty()){
                int from=queue[begin++];for(auto arc:adj[from]){
                    int to=arc.v;
                    if(root[to]<0){root[to]=i;parent[to]=from;cause[to]=arc.support;par[to]=1-par[from];queue[end++]=to;}
                    else if(par[to]==par[from]){
                        path(from);path(to);core.push_back(arc.support);break;
                    }
                }
            }
        }
        if(core.empty())for(auto [i,j,k]:nae)if(root[i]==root[j]&&root[j]==root[k]&&par[i]==par[j]&&par[j]==par[k]){
            path(i);path(j);path(k);break;
        }
        if(core.empty()){
            if(orient_and_save(m,root,par,nae))return true;
            if(!spare)return false;
            for(int i=0;i<136;i++)if(m[i])core.push_back(i);
        }
        if(!spare)return false;
        std::sort(core.begin(),core.end());core.erase(std::unique(core.begin(),core.end()),core.end());
        for(int p:core){--m[p];bool ok=colorable(m,spare-1);++m[p];if(ok)return true;}
        return false;
    }
    bool check_colors(const Domains& domain){
        ++leaves;std::array<int,136> m{};int total=0;
        for(int e=0;e<data.np;e++)m[data.pi[ti[data.ta[e]]][ti[data.tb[e]]]]=wt[e];
        for(int i=0;i<r;i++){
            int a=std::countr_zero(domain[i]);
            for(int x=0;x<k;x++)m[data.pi[ri[i]][ti[x]]]=shape[i]->multiplicities[a][x];
            for(int j=0;j<i;j++)m[data.pi[ri[i]][ri[j]]]=!(a&std::countr_zero(domain[j])&conf[i][j]);
        }
        for(int v:m)total+=v;
        if(total<138)throw std::runtime_error("projected score");
        return colorable(m,total-138);
    }
    bool search(Domains domain,int needed){
        if(++nodes>limit){unknown=true;return true;}
        while(true){
            int upper=0,who=-1,small=17;bool changed=false;
            int emax[15]{},m_ub[15][4]{},sum_outer[4]{},max_e[15][16]{};
            for(int i=0;i<r;i++){
                uint16_t original=domain[i],kept=original;int maxscore=-700;
                for(unsigned bits=original;bits;bits&=bits-1){
                    int D=std::countr_zero(bits),g=shape[i]->gain[D],budget=g-required[i],cost=0;
                    bool ordered=true;
                    for(int j=0;j<r&&ordered;j++)if(twin[i][j]){
                        if(j<i)ordered=domain[j]&((2u<<D)-1);
                        else ordered=domain[j]&(~0u<<D);
                    }
                    if(!ordered){kept^=1u<<D;continue;}
                    for(int j=0;j<r;j++)cost+=!(domain[j]&data.compatible[conf[i][j]][D]);
                    if(cost>budget){kept^=1u<<D;continue;}
                    maxscore=std::max(maxscore,2*g-cost);
                    max_e[i][D]=budget-cost;emax[i]=std::max(emax[i],budget-cost);
                    for(int x=0;x<k;x++)m_ub[i][x]=std::max<int>(m_ub[i][x],shape[i]->multiplicities[D][x]);
                }
                if(!kept)return false;upper+=maxscore;
                if(kept!=original){domain[i]=kept;changed=true;}
                for(int x=0;x<k;x++)sum_outer[x]+=m_ub[i][x];
                int n=std::popcount(kept);
                if(n>1&&n<small){small=n;who=i;}
            }
            if(upper<2*needed)return false;
            for(int x=0;x<k;x++)if(sum_outer[x]+ttstar[x]<outside_goal[x])return false;
            int lower_e[15]{};
            for(int i=0;i<r;i++)for(int j=0;j<i;j++){
                int lb=cpair[i][j]-10;
                lower_e[i]=std::max(lower_e[i],lb-emax[j]);lower_e[j]=std::max(lower_e[j],lb-emax[i]);
                // The strongest light-weight form for a triple of R vertices uses their codegrees in the old core.
                for(int z=0;z<j;z++){
                    int b=cpair[i][j]+cpair[j][z]+cpair[i][z]-30-edge3[z][j][i];
                    lower_e[i]=std::max(lower_e[i],b-emax[j]-emax[z]);
                    lower_e[j]=std::max(lower_e[j],b-emax[i]-emax[z]);
                    lower_e[z]=std::max(lower_e[z],b-emax[i]-emax[j]);
                }
            }
            for(int i=0;i<r;i++)for(unsigned f=domain[i];f;f&=f-1){
                int D=std::countr_zero(f);bool ok=max_e[i][D]>=lower_e[i];
                for(int x=0;x<k&&ok;x++)ok=sum_outer[x]-m_ub[i][x]+shape[i]->multiplicities[D][x]+ttstar[x]>=outside_goal[x];
                if(!ok){domain[i]^=1u<<D;changed=true;if(!domain[i])return false;}
            }
            if(changed)continue;
            if(who<0)return check_colors(domain);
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
            std::fill(ttstar,ttstar+4,0);
            for(int e=0;e<data.np;e++){wt[e]=data.weight[p][e];ttstar[data.ta[e]]+=data.weight[p][e];ttstar[data.tb[e]]+=data.weight[p][e];}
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
    if(argc!=6)return 2;std::ifstream in(argv[1]),seeds("../../erdos500-17/level-16.txt");int cutoff=std::stoi(argv[2]);std::ofstream pp(argv[3],std::ios::app),stats(argv[4],std::ios::app);int skip=std::stoi(argv[5]),line=0;
    std::vector<Triple> ts;for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int z=j+1;z<16;z++)ts.push_back({i,j,z});
    std::vector<Seed> graphs;std::string s;while(seeds>>s)graphs.push_back(parse(s,ts));
    Templates t(4);int seed,T,orb;int cnt[3]{};long long nodes=0;
    while(in>>seed>>T>>orb){if(line++<skip)continue;Fast f(graphs.at(seed),T,t,cutoff);f.witness="novel12-witness/"+std::to_string(seed)+"-"+std::to_string(T)+".txt";bool r=f.solve();int q=r?(f.unknown?2:1):0;cnt[q]++;nodes+=f.nodes;
        if(q)pp<<seed<<" "<<T<<" "<<orb<<" "<<q<<std::endl;
        stats<<seed<<" "<<T<<" "<<orb<<" "<<q<<" "<<f.nodes<<" "<<f.checked<<" "<<f.leaves<<std::endl;}
    std::cout<<"unsat "<<cnt[0]<<" actual link pair "<<cnt[1]<<" cutoff "<<cnt[2]<<" nodes "<<nodes<<"\n";
}
