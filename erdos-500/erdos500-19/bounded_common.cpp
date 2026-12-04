// A common set of s deleted-pair neighbours must be independent in the
// intersection of two link graphs and avoid old points of full link degree.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <vector>

namespace {
using Mask=std::uint32_t;

bool independent(const Mask* adj, Mask live, int need) {
    if (need<=0) return true;
    const int remaining=std::popcount(live);
    if (remaining<need) return false;
    int best=-1, highest=0;
    for (Mask t=live;t;t&=t-1) {
        int v=std::countr_zero(t);
        int d=std::popcount(adj[v]&live);
        if(d>highest) { highest=d; best=v; }
    }
    if (best<0) return true;
    Mask other=live ^ (Mask(1)<<best);
    if (remaining>need && independent(adj,other,need)) return true;
    return independent(adj,other & ~adj[best],need-1);
}
}

extern "C" __declspec(dllexport) long long compatible(int n, int s, int count,
       const Mask* links,const Mask* only_one,void(*record)(int,int)) {
    std::vector<Mask> allowed(count,0);
    for(int i=0;i<count;++i) for(int v=0;v<n;++v)
        if (std::popcount(links[i*n+v])<s) allowed[i]|=Mask(1)<<v;
    long long accepted=0;
    for(int i=0;i<count;++i) for(int j=i+1;j<count;++j) {
        Mask common[20], live=allowed[i]&allowed[j];
        if (std::popcount(live)<s) continue;
        bool valid=true;
        for(int v=0;v<n;++v) {
            common[v]=links[i*n+v]&links[j*n+v];
            if (common[v]&only_one[v]) {valid=false;break;}
        }
        if(valid && independent(common,live,s)) {++accepted;record(i,j);}
    }
    return accepted;
}
