#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

constexpr int N=15;
constexpr unsigned all=(1U<<N)-1;
using Row=std::array<unsigned,N>;
using Degrees=std::array<int,N>;
int pop(unsigned x){return std::popcount(x);}
int idx(unsigned x){return std::countr_zero(x);}
int bin[16][16]{};
struct Solver {
    unsigned through[N][N]{};
    int codeg[N][N]{};
    std::vector<Degrees> autos;
    Degrees d{};
    long long lowsets=0, assigned=0, lex=0, capacity=0, nodes=0, valid=0;
    unsigned long long limit;
    int target=61;
    bool found=false,cutoff=false;
    Row solution{};

    bool canonical(const Degrees& seq) const {
        for(const auto& p:autos) {
            for(int i=0;i<N;++i) {
                if(seq[p[i]]>seq[i])return false;
                if(seq[p[i]]<seq[i])break;
            }
        }
        return true;
    }
    bool factor(unsigned live,const Row& available,const Degrees& need,Row& adj) {
        if(++nodes>limit){cutoff=true;return false;}
        if(!live)return true;
        int row=-1,ways=10000000;
        unsigned tight=0;
        for(unsigned it=live;it;it&=it-1){
            int i=idx(it),cap=pop(available[i]&live);
            if(need[i]<0||need[i]>cap)return false;
            if(need[i]==cap)tight|=1U<<i;
        }
        for(unsigned it=live;it;it&=it-1){
            int i=idx(it);
            unsigned opts=available[i]&live;
            int must=pop(opts&tight);
            if(must>need[i])return false;
            int w=bin[pop(opts)-must][need[i]-must];
            if(w<ways){ways=w;row=i;}
        }
        unsigned r=1U<<row,rem=live^r;
        unsigned options=available[row]&live,must=options&tight,free=options^must;
        int want=need[row]-pop(must);
        for(unsigned sub=free;;sub=(sub-1)&free){
            if(pop(sub)==want){
                unsigned keep=must|sub;
                Row avail2=available;
                Degrees need2=need;
                bool ok=true;
                for(unsigned it=keep;it;it&=it-1){
                    int v=idx(it);
                    avail2[v]&=~(keep&through[row][v]);
                    --need2[v];
                    if(need2[v]>pop(avail2[v]&rem)){ok=false;break;}
                }
                if(ok){
                    adj[row]|=keep;
                    for(unsigned it=keep;it;it&=it-1)adj[idx(it)]|=r;
                    if(factor(rem,avail2,need2,adj))return true;
                    adj[row]&=~keep;
                    for(unsigned it=keep;it;it&=it-1)adj[idx(it)]&=~r;
                    if(cutoff)return false;
                }
            }
            if(!sub)break;
        }
        return false;
    }
    void inspect(int pivot=-1,unsigned neighbors=0){
        ++assigned;
        Row avail{};
        for(int i=0;i<N;++i)for(int j=i+1;j<N;++j){
            int minsum=target-55+codeg[i][j];
            if(d[i]+d[j]<minsum)return;
            if(d[i]+d[j]>minsum){avail[i]|=1U<<j;avail[j]|=1U<<i;}
        }
        if(pivot>=0){
            if(neighbors&~avail[pivot])return;
            avail[pivot]=neighbors;
            for(int i=0;i<N;++i)if(!(neighbors>>i&1U))avail[i]&=~(1U<<pivot);
        }
        for(int i=0;i<N;++i)if(pop(avail[i])<d[i])return;
        ++capacity;
        if(!canonical(d))return;
        ++lex;
        Row adj{};
        if(factor(all,avail,d,adj)){
            found=true;solution=adj;++valid;
        }
    }
    void excess(int v,int left,unsigned low) {
        if(found||cutoff)return;
        while(v<N && (low>>v&1U))++v;
        if(v==N){if(!left)inspect();return;}
        int remaining=pop((all&~((1U<<(v+1))-1))&~low);
        for(int x=std::max(0,left-6*remaining);x<=std::min(6,left);++x){
            d[v]=8+x;
            excess(v+1,left-x,low);
        }
    }
    void run(unsigned min_degree,bool symmetry) {
        if(!symmetry)autos.clear();
        if(min_degree==6){
            // If d(v)=6, summing the pair inequalities with pivot v gives
            // sum_{j!=v} d(j)=116=sum_j codeg(v,j)+|N_L(v)|. All are tight.
            if(target!=61)std::abort();
            for(int v=0;v<N;++v)for(unsigned nb=0;nb<=all;++nb){
                if(nb>>v&1U || pop(nb)!=6)continue;
                for(int j=0;j<N;++j)d[j]=codeg[v][j]+int(nb>>j&1U);
                d[v]=6;
                if(*std::min_element(d.begin(),d.end())<6)continue;
                inspect(v,nb);
                if(found||cutoff)return;
            }
            return;
        }
        for(unsigned low=0;low<=all;++low){
            if(found||cutoff)return;
            if(min_degree==8 && low)break;
            bool ok=true;
            for(unsigned it=low;it;it&=it-1){
                int i=idx(it);
                for(unsigned jt=it&(it-1);jt;jt&=jt-1)
                    if(14<target-55+codeg[i][idx(jt)])ok=false;
            }
            if(!ok)continue;
            // Full degree lex-maximisation is postponed until inspect().
            ++lowsets;
            for(int i=0;i<N;++i)d[i]=(low>>i&1U)?7:8;
            excess(0,2*target-8*N+pop(low),low);
        }
    }
};

#ifndef DEGREE_EXTENSION_LIBRARY
int main(int argc,char**argv){
    if(argc<3)return 2;
    std::ifstream in(argv[1]);
    Solver s;s.limit=std::stoull(argv[2]);
    int ng;if(!(in>>ng))return 2;
    for(int i=0;i<275;++i){
        int a,b,c;in>>a>>b>>c;
        for(auto t: {std::array<int,3>{a,b,c},{b,c,a},{c,a,b}}){
            s.through[t[0]][t[1]]|=1U<<t[2];s.through[t[1]][t[0]]|=1U<<t[2];
            ++s.codeg[t[0]][t[1]];++s.codeg[t[1]][t[0]];
        }
    }
    for(int j=0;j<ng;++j){Degrees g;for(int&v:g)in>>v;s.autos.push_back(g);}
    if(!in)return 2;
    for(int i=0;i<=15;++i){bin[i][0]=bin[i][i]=1;for(int j=1;j<i;++j)bin[i][j]=bin[i-1][j-1]+bin[i-1][j];}
    if(argc>=5)s.target=std::stoi(argv[4]);
    auto start=std::chrono::steady_clock::now();
    s.run(argc>=4?std::stoul(argv[3]):7,argc<6);
    std::cout<<argv[1]<<" target="<<s.target<<" lowsets="<<s.lowsets<<" assigned="<<s.assigned
        <<" capacity="<<s.capacity<<" lex="<<s.lex<<" nodes="<<s.nodes
        <<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
        <<" result="<<(s.found?"SAT":s.cutoff?"UNKNOWN":"UNSAT")<<"\n";
    if(s.found){
        std::cout<<"link";
        for(unsigned row:s.solution)std::cout<<" "<<row;
        std::cout<<"\n";
    }
}
#endif
