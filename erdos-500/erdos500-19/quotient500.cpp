// Exact search over uniform substitutions with up to six nonempty parts.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

using i64=std::int64_t;
using Pair=std::array<int,2>;
using Triple=std::array<int,3>;
i64 choose2(i64 n) { return n*(n-1)/2; }
i64 turan(i64 n) {
    i64 a=n/3,b=(n+1)/3,c=(n+2)/3;
    return a*b*c+choose2(a)*b+choose2(b)*c+choose2(c)*a;
}

struct Search {
    int k, split, left_count=1, right_count=1;
    std::vector<Pair> pairs;
    std::vector<Triple> triples;
    std::vector<int> quads, broken, permitted, sinks, weights;
    std::vector<i64> low, high, sinkvalue, allowedvalue;
    int best_code=-1, best_mask=0;
    explicit Search(int classes):k(classes),weights(k) {
        for (int i=0;i<k;++i) for (int j=i+1;j<k;++j) {
            pairs.push_back({i,j});
            for (int l=j+1;l<k;++l) triples.push_back({i,j,l});
        }
        for (int set=0;set<(1<<k);++set) if(std::popcount(unsigned(set))==4) {
            int mask=0;
            for (int i=0;i<int(triples.size());++i) {
                auto [a,b,c]=triples[i];
                if ((set>>a&1)&&(set>>b&1)&&(set>>c&1)) mask|=1<<i;
            }
            quads.push_back(mask);
        }
        broken.resize(1<<triples.size());
        for (int m=0;m<int(broken.size());++m)
            for(int q:quads) if((m&q)==q) {broken[m]=q;break;}
        split=pairs.size()/2;
        for (int i=0;i<int(pairs.size());++i)
            (i<split?left_count:right_count)*=3;
        for (int code=0;code<left_count*right_count;++code) {
            int v=code, adj[6]={}, sink=0, ts=0;
            for (auto [a,b]:pairs) {
                if(v%3==1) adj[a]|=1<<b;
                if(v%3==2) adj[b]|=1<<a;
                v/=3;
            }
            for(int i=0;i<k;++i) if(!adj[i]) sink|=1<<i;
            for(int i=0;i<int(triples.size());++i) {
                auto [a,b,c]=triples[i];
                int vs=(1<<a)|(1<<b)|(1<<c);
                if(std::popcount(unsigned(vs&adj[a]))<2 &&
                   std::popcount(unsigned(vs&adj[b]))<2 &&
                   std::popcount(unsigned(vs&adj[c]))<2) ts|=1<<i;
            }
            permitted.push_back(ts);
            sinks.push_back(sink);
        }
        low.resize(left_count); high.resize(right_count);
        allowedvalue.resize(broken.size());sinkvalue.resize(1<<k);
    }
    void fill_arcs(int begin,int end,std::vector<i64>& values) {
        int span=1;
        values[0]=0;
        for(int h=begin;h<end;++h) {
            auto [a,b]=pairs[h];
            i64 f=choose2(weights[a])*weights[b],r=choose2(weights[b])*weights[a];
            for(int i=0;i<span;++i) {
                values[span+i]=values[i]+f;values[2*span+i]=values[i]+r;
            }
            span*=3;
        }
    }
    i64 evaluate() {
        fill_arcs(0,split,low);fill_arcs(split,pairs.size(),high);
        for(int m=1;m<int(sinkvalue.size());++m) {
            int j=std::countr_zero(unsigned(m));
            sinkvalue[m]=sinkvalue[m&(m-1)]+turan(weights[j]);
        }
        for(int m=1;m<int(allowedvalue.size());++m) {
            int q=broken[m];
            if(!q) {
                auto [a,b,c]=triples[std::countr_zero(unsigned(m))];
                allowedvalue[m]=allowedvalue[m&(m-1)]+i64(weights[a])*weights[b]*weights[c];
            } else {
                i64 best=0;
                for(;q;q&=q-1) best=std::max(best,allowedvalue[m^(q&-q)]);
                allowedvalue[m]=best;
            }
        }
        i64 best=-1;
        int code=0;
        for(i64 r:high)for(i64 l:low) {
            auto s=r+l+sinkvalue[sinks[code]]+allowedvalue[permitted[code]];
            if(s>best) {best=s;best_code=code;}
            ++code;
        }
        best_mask=permitted[best_code];
        while(int q=broken[best_mask]) {
            int sub=best_mask;
            for(;q;q&=q-1) {
                int t=best_mask^(q&-q);
                if(allowedvalue[t]==allowedvalue[best_mask]) {sub=t;break;}
            }
            if(sub==best_mask) throw std::logic_error("missing optimal branch");
            best_mask=sub;
        }
        return best;
    }
    i64 best=0, cases=0, ties=0;
    std::vector<int> best_weights;
    int best_arcs=0,best_triples=0;
    void part(int pos,int remaining,int cap) {
        if(pos==k) {
            if(remaining) return;
            ++cases;auto z=evaluate();
            if(z>best || !ties) {
                best=z;ties=0;best_weights=weights;best_arcs=best_code;best_triples=best_mask;
            }
            if(z==best)++ties;
            return;
        }
        int slots=k-pos;
        for(int x=(remaining+slots-1)/slots;x<=std::min(cap,remaining-slots+1);++x) {
            weights[pos]=x;part(pos+1,remaining-x,x);
        }
    }
    void run(int n,std::ofstream& log) {
        best=cases=ties=0;part(0,n,n);
        log<<k<<" "<<n<<" "<<cases<<" "<<best<<" "<<turan(n)<<" "<<ties<<" "<<best_arcs<<" "<<best_triples;
        for(int x:best_weights)log<<" "<<x;
        log<<std::endl;
        std::cout<<k<<" parts, n="<<n<<" configurations="<<cases<<" maximum="<<best<<" target="<<turan(n)+1<<std::endl;
    }
};
int main(int argc,char**argv) {
    if(argc!=5)return 1;
    int k=std::stoi(argv[1]),m=std::stoi(argv[2]),n=std::stoi(argv[3]);
    if(k<2 || k>6 || m<k || n<m)return 2;
    Search search(k);std::ofstream f(argv[4]);
    for(int order=m;order<=n;++order)search.run(order,f);
}
