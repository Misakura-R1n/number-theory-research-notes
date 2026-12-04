#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <memory>

namespace {
constexpr int N=17, ALL=(1<<N)-1, TARGET=79;
using Row=unsigned;
using Rows=std::array<Row,N>;
int pop(Row r){return std::popcount(r);}
int first(Row r){return std::countr_zero(r);}
struct State {Rows sel{},can{};int used=0;};
struct Search {
    unsigned old[N][N]{};
    int min_degree[N]{},pair_bound[N][N]{},choose[N+1][N+1]{};
    int cap[1<<N]{};
    long long nodes=0;
    void (*emit)(const unsigned*);
    void prepare(const unsigned* table) {
        int d[N]{};
        for(int i=0;i<N;++i)for(int j=0;j<N;++j) {
            old[i][j]=table[i*N+j];
            d[i]+=pop(old[i][j]);
        }
        for(int i=0;i<N;++i)d[i]/=2;
        for(int i=0;i<N;++i){
            min_degree[i]=79-d[i];
            for(int j=0;j<N;++j)pair_bound[i][j]=149-d[i]-d[j]+pop(old[i][j]);
        }
        for(int i=0;i<=N;++i) {
            choose[i][0]=choose[i][i]=1;
            for(int j=1;j<i;++j)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
        }
        std::array<int,19> ex{};
        for(int n=0;n<=18;++n){
            int a=n/3,b=(n+1)/3,c=(n+2)/3;
            ex[n]=a*b*c+a*(a-1)/2*b+b*(b-1)/2*c+c*(c-1)/2*a;
        }
        // Each subset U together with the new vertex is a tetrahedron-free graph.
        // The established extremal bounds through 17 suffice. The full set is fixed.
        auto count=std::make_unique<int[]>(1<<N);
        for(unsigned s=1;s<=ALL;++s){
            unsigned r=s&(s-1);int v=first(s),incident=0, size=pop(s);
            for(unsigned t=r;t;t&=t-1)incident+=pop(old[v][first(t)]&r);
            count[s]=count[r]+incident/2;
            cap[s]=s==ALL?TARGET:std::min(size*(size-1)/2,ex[size+1]-count[s]);
            if(size>=3){
                int sum=0;for(unsigned t=s;t;t&=t-1)sum+=cap[s^(t&-t)];
                cap[s]=std::min(cap[s],sum/(size-2));
            }
        }
    }
    void visit(State s,unsigned live) {
        ++nodes;
        const int need=TARGET-s.used;
        if(need<0 || need>cap[live])return;
        int lo[N],hi[N],have[N];
        Rows forced{};
        for(int i=0;i<N;++i) {
            have[i]=pop(s.sel[i]);hi[i]=have[i]+pop(s.can[i]);
            lo[i]=std::max(have[i],min_degree[i]);
            if(live>>i&1)lo[i]=std::max(lo[i],have[i]+need-cap[live^(1U<<i)]);
            if(hi[i]<lo[i])return;
        }
        // Every absent pair must have a common selected neighbor forming an old triple.
        // If it has no possible witness the pair is compulsory, even if still undecided.
        for(int i=0;i<N;++i){
            unsigned pi=s.sel[i]|s.can[i];
            for(int j=i+1;j<N;++j) {
                int chosen=s.sel[i]>>j&1;
                int b=pair_bound[i][j]+chosen;
                if(hi[i]+hi[j]<b)return;
                lo[i]=std::max(lo[i],b-hi[j]);lo[j]=std::max(lo[j],b-hi[i]);
                if(chosen)continue;
                unsigned bit=1U<<j,back=1U<<i;
                if(hi[i]+hi[j]==b && (s.can[i]&bit)){
                    s.can[i]^=bit;s.can[j]^=back;
                }
                if(!(pi&(s.sel[j]|s.can[j])&old[i][j])){
                    if(!(s.can[i]&bit))return;
                    forced[i]|=bit;forced[j]|=back;
                }
            }
        }
        int sumlo=0,sumhi=0;
        for(int i=0;i<N;++i){
            hi[i]=have[i]+pop(s.can[i]);
            lo[i]=std::max(lo[i],have[i]+pop(forced[i]));
            if(lo[i]>hi[i])return;
            sumlo+=lo[i];sumhi+=hi[i];
        }
        if(sumlo>2*TARGET || sumhi<2*TARGET)return;
        if(!live){if(!need)emit(s.sel.data());return;}
        unsigned saturated=0;
        for(unsigned it=live;it;it&=it-1) {
            int i=first(it),prior=lo[i];
            lo[i]=std::max(lo[i],2*TARGET-(sumhi-hi[i]));
            hi[i]=std::min(hi[i],2*TARGET-(sumlo-prior));
            if(lo[i]>hi[i])return;
            if(pop(s.can[i])==lo[i]-have[i])saturated|=1U<<i;
        }
        int best=1000000,v=-1,lower=0,upper=0;
        unsigned req=0,options=0;
        for(unsigned it=live;it;it&=it-1) {
            int i=first(it);
            unsigned r=(s.can[i]&saturated)|forced[i],f=s.can[i]^r;
            int nr=pop(r),nf=pop(f);
            int low=std::max(0,lo[i]-have[i]-nr),high=std::min(nf,hi[i]-have[i]-nr);
            if(low>high)return;
            int ways=0;for(int j=low;j<=high;++j)ways+=choose[nf][j];
            if(ways<best){best=ways;v=i;req=r;options=f;lower=low;upper=high;}
        }
        unsigned rest=live^(1U<<v);
        for(unsigned sub=options;;sub=(sub-1)&options){
            int k=pop(sub);
            if(k>=lower && k<=upper) {
                unsigned keep=req|sub;
                State t=s;
                t.sel[v]|=keep;t.used+=pop(keep);t.can[v]=0;
                for(unsigned a=rest;a;a&=a-1)t.can[first(a)]&=~(1U<<v);
                for(unsigned a=keep;a;a&=a-1){
                    int j=first(a);t.sel[j]|=1U<<v;t.can[j]&=~(keep&old[v][j]);
                }
                visit(t,rest);
            }
            if(!sub)break;
        }
    }
};
}
extern "C" __declspec(dllexport) long long maximal(const unsigned* table,void(*emit)(const unsigned*)){
    auto search=std::make_unique<Search>();search->prepare(table);search->emit=emit;
    State start;for(int i=0;i<N;++i)start.can[i]=ALL^(1U<<i);
    search->visit(start,ALL);return search->nodes;
}
