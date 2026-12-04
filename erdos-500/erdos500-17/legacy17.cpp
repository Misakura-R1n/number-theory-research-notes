#include <algorithm>
#include <bit>
#include <cstdint>

// Independently enumerate links by completely deciding a row at each step.
// Only forbidden edges on the remaining vertices are propagated.
namespace {
struct Frame {
    unsigned adj[17]{}, forbid[17]{};
};
struct Runner {
    int n,need[17];
    unsigned through[17][17]{};
    void (*report)(const unsigned*);
    static int count(unsigned x) { return std::popcount(x); }
    static int index(unsigned x) { return std::countr_zero(x); }
    void walk(unsigned live,int edges_left,const Frame& g) {
        int cap[17]{},demand[17]{},twice_capacity=0,twice_demand=0;
        unsigned avail[17]{},tight=0;
        for(unsigned it=live;it;it&=it-1) {
            int i=index(it);
            avail[i]=live & ~(1U<<i) & ~g.forbid[i];
            cap[i]=count(avail[i]);
            demand[i]=std::max(0,need[i]-count(g.adj[i]));
            if(demand[i]>cap[i]) return;
            if(demand[i]==cap[i]) tight|=1U<<i;
            twice_capacity+=cap[i]; twice_demand+=demand[i];
        }
        if(2*edges_left>twice_capacity||2*edges_left<twice_demand) return;
        if(edges_left==0) { report(g.adj); return; }
        int row=-1,score=10000;
        for(unsigned it=live;it;it&=it-1) {
            int i=index(it);
            int must=count(tight & avail[i]);
            int v=3*(cap[i]-must)+std::min(cap[i]-must,2*(cap[i]-demand[i]));
            if (v<score) {row=i; score=v;}
        }
        if(row<0) return;
        unsigned rbit=1U<<row, rem=live^rbit, must=avail[row]&tight;
        unsigned maybe=avail[row]^must;
        int min_sel=std::max(demand[row],edges_left-(twice_capacity/2-cap[row]));
        for(unsigned subset=maybe;;subset=(subset-1)&maybe) {
            unsigned keep=must|subset;
            int deg=count(keep);
            if(deg>=min_sel && deg<=edges_left) {
                Frame next=g;
                next.adj[row]|=keep;
                for(unsigned sy=keep;sy;sy&=sy-1) {
                    int j=index(sy);
                    next.adj[j]|=rbit;
                    next.forbid[j]|=keep & through[row][j];
                }
                walk(rem,edges_left-deg,next);
            }
            if(subset==0) break;
        }
    }
};
}

extern "C" __declspec(dllexport) void rowlinks(int n,int target,const int *mins,const unsigned *ts,
                                                void (*output)(const unsigned*)) {
    Runner r{};
    r.n=n; r.report=output;
    for(int i=0;i<n;++i) {
        r.need[i]=mins[i];
        for(int j=0;j<n;++j) r.through[i][j]=ts[n*i+j];
    }
    Frame init{};
    r.walk((1U<<n)-1,target,init);
}
