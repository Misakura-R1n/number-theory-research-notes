#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>

// Symmetric 14-bit adjacency rows; edges on and off are never revisited.
namespace {
using mask = unsigned;
int pc(mask a) { return std::popcount(a); }
int bit(mask a) { return std::countr_zero(a); }
struct State {
    std::array<mask,18> yes{}, can{};
    int edges=0;
};
struct Search {
    int n, target;
    mask triangles[18][18]{};
    int mindeg[18]{};
    using Callback = void (*)(const unsigned*);
    Callback emit;

    void reject(State& s,int a,int b) {
        s.can[a] &= ~(1U<<b);
        s.can[b] &= ~(1U<<a);
    }
    bool select(State& s,int a,int b) {
        if (!(s.can[a] & (1U<<b))) return bool(s.yes[a] & (1U<<b));
        reject(s,a,b);
        s.yes[a] |= 1U<<b;
        s.yes[b] |= 1U<<a;
        ++s.edges;
        mask t=triangles[a][b];
        if (t & s.yes[a] & s.yes[b]) return false;
        mask right=t & s.yes[a] & s.can[b];
        while (right) { int c=bit(right); right&=right-1; reject(s,b,c); }
        mask left=t & s.yes[b] & s.can[a];
        while (left) { int c=bit(left); left&=left-1; reject(s,a,c); }
        return true;
    }
    void visit(State s) {
        int branch=-1;
        for (;;) {
            int total_can=0, total_wanted=0, rank=100000;
            bool propagate=false;
            if (s.edges>target) return;
            for (int a=0;a<n;++a) {
                int can=pc(s.can[a]);
                int need=std::max(0,mindeg[a]-pc(s.yes[a]));
                if (need>can) return;
                total_can+=can;
                total_wanted+=need;
                if (can==0) continue;
                if (need==can) {
                    mask forced=s.can[a];
                    while (forced) {
                        int b=bit(forced); forced&=forced-1;
                        if (!select(s,a,b)) return;
                    }
                    propagate=true;
                    break;
                }
                // Few optional neighbors and tight degree bounds minimize the
                // number of masks of this row consistent with the final link.
                int score=4*can+std::min(can,2*(can-need));
                if (score<rank) {rank=score; branch=a;}
            }
            if (propagate) continue;
            if (s.edges+total_can/2<target || total_wanted>2*(target-s.edges)) return;
            if (s.edges==target) { if (total_wanted==0) emit(s.yes.data()); return; }
            if (total_can==0) return;
            break;
        }
        mask options=s.can[branch];
        int min_add=std::max(0,mindeg[branch]-pc(s.yes[branch]));
        int max_add=target-s.edges;
        for (mask chosen=options;;chosen=(chosen-1)&options) {
            int count=pc(chosen);
            if (min_add<=count && count<=max_add) {
                State next=s;
                mask dropped=options^chosen;
                while (dropped) {int v=bit(dropped); dropped&=dropped-1; reject(next,branch,v);}
                bool ok=true;
                for(mask more=chosen;more;more&=more-1) {
                    if (!select(next,branch,bit(more))) {ok=false; break;}
                }
                if (ok) visit(next);
            }
            if (!chosen) break;
        }
    }
};
}

extern "C" __declspec(dllexport) void links(int n,int target,const int *min_degree,
                                             const unsigned *triangles,void (*emit)(const unsigned*)) {
    Search search{};
    search.n=n; search.target=target; search.emit=emit;
    State state;
    for(int i=0;i<n;i++) {
        state.can[i]=((1U<<n)-1)^(1U<<i);
        search.mindeg[i]=min_degree[i];
        for(int j=0;j<n;j++) search.triangles[i][j]=triangles[n*i+j];
    }
    search.visit(state);
}
