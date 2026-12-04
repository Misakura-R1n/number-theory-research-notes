// Directed search among ALL three-part blow-ups for fixed n and r=3 or 4.
// An output survivor needs an exact packing test and an extremal upper bound.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using Mask=unsigned;
using Counts=std::array<int,3>;
struct Shape {unsigned req; int count=0;};
struct Clique {unsigned req;std::array<int,5> face;};

struct Part {
    int n,r;Counts sizes;std::vector<Counts> types;
    std::vector<int> type_weights,edges_by_mask;
    std::vector<Shape> shapes;
    std::vector<Clique> cliques;
    std::vector<int> stamps;int epoch=1;
    std::vector<std::vector<int>> scans;
    Counts counts(Mask m) const {
        unsigned a=(1U<<sizes[0])-1,b=((1U<<sizes[1])-1)<<sizes[0];
        return {std::popcount(m&a),std::popcount(m&b),std::popcount(m&~(a|b))};
    }
    Part(int n0,int r0,Counts sz):n(n0),r(r0),sizes(sz) {
        int lim=1<<n;
        std::vector<int> edgeid(lim,-1),edge_type(lim,-1);
        for(int i=0;i<lim;++i)if(std::popcount((unsigned)i)==r) {
            Counts c=counts(i);
            auto pos=std::find(types.begin(),types.end(),c);
            int id=(int)(pos-types.begin());
            if(pos==types.end()){types.push_back(c);type_weights.push_back(0);}
            ++type_weights[id];edge_type[i]=id;edgeid[i]=stamps.size();stamps.push_back(0);
        }
        for(int q=0;q<lim;++q)if(std::popcount((unsigned)q)==r+1) {
            int at=0;Clique el{};
            for(int it=q;it;it&=it-1) {
                int e=q^(it&-it);el.req|=1U<<edge_type[e];el.face[at++]=edgeid[e];
            }
            cliques.push_back(el);
            auto pos=std::find_if(shapes.begin(),shapes.end(),[&](Shape x){return x.req==el.req;});
            if(pos==shapes.end())shapes.push_back({el.req,1});else ++pos->count;
        }
        edges_by_mask.resize(1<<types.size());
        for(unsigned m=1;m<edges_by_mask.size();++m)
            edges_by_mask[m]=edges_by_mask[m&(m-1)]+type_weights[std::countr_zero(m)];
        std::vector<int> perm(cliques.size());std::iota(perm.begin(),perm.end(),0);
        std::mt19937 rng(71904);for(int rol=0;rol<4;++rol){std::shuffle(perm.begin(),perm.end(),rng);scans.push_back(perm);}
    }
    int ncliques(unsigned m) const {
        int val=0;for(auto s:shapes)if((m&s.req)==s.req)val+=s.count;return val;
    }
    int greedy(unsigned m,int target) {
        int best=0;
        for(auto& order:scans) {
            ++epoch;int k=0;
            for(int j:order) {
                auto& c=cliques[j];if((c.req&m)!=c.req)continue;
                bool free=true;for(int i=0;i<=r;++i)if(stamps[c.face[i]]==epoch){free=false;break;}
                if(!free)continue;
                for(int i=0;i<=r;++i)stamps[c.face[i]]=epoch;
                if(++k>=target)return k;
            }
            best=std::max(k,best);
        }
        return best;
    }
    int cover(unsigned m,int cap) const {
        std::vector<int> live;
        for(int j=0;j<(int)cliques.size();++j)if((cliques[j].req&m)==cliques[j].req)live.push_back(j);
        int cost=0;
        while(!live.empty()&&cost<=cap){
            std::vector<int> d(stamps.size(),0);
            for(int j:live)for(int a=0;a<=r;++a)++d[cliques[j].face[a]];
            int v=(int)(std::max_element(d.begin(),d.end())-d.begin());
            live.erase(std::remove_if(live.begin(),live.end(),[&](int j){
                const auto& f=cliques[j].face;return std::find(f.begin(),f.begin()+r+1,v)!=f.begin()+r+1;
            }),live.end());
            ++cost;
        }
        return cost;
    }
};

int main(int argc,char**argv) {
    if(argc<4)return 2;
    const int n=std::stoi(argv[1]),r=std::stoi(argv[2]);
    int lower=std::stoi(argv[3]);
    if(n>=22||r<3||r>4)return 2;
    std::vector<Part> ps;
    for(int a=1;a<=n/3;++a)for(int b=a;2*b<=n-a;++b)ps.emplace_back(n,r,Counts{a,b,n-a-b});
    for(auto& p:ps)
        for(unsigned m=0;m<p.edges_by_mask.size();++m)
            if(p.edges_by_mask[m]>lower&&p.ncliques(m)==0)lower=p.edges_by_mask[m];
    std::uint64_t seen=0,dense=0,afterfrac=0,afterpack=0,left=0;
    for(auto& p:ps)for(unsigned m=0;m<p.edges_by_mask.size();++m) {
        ++seen;int e=p.edges_by_mask[m],t=(e-lower-1)/r;
        if(e<=lower+4*r)continue;
        ++dense;int u=p.ncliques(m);
        if(u>n*t)continue;
        ++afterfrac;
        int target=std::min(t+1,(u+2*r-2)/(2*r-1));
        int k=p.greedy(m,target);
        if(k>=target)continue;
        ++afterpack;
        if(p.cover(m,r*k)<=r*k)continue;
        ++left;
        std::cout<<"survivor "<<n<<' '<<r<<' '<<p.sizes[0]<<' '<<p.sizes[1]<<' '<<p.sizes[2]
                 <<" e "<<e<<" t "<<t<<" lower-pack "<<k<<" u "<<u<<" types";
        for(int j=0;j<(int)p.types.size();++j)if((m>>j)&1)
            std::cout<<' '<<p.types[j][0]<<p.types[j][1]<<p.types[j][2];
        std::cout<<'\n';
    }
    std::cout<<"n="<<n<<" r="<<r<<" ex_lower="<<lower<<" patterns="<<seen<<" dense="<<dense
             <<" after_fractional="<<afterfrac<<" after_greedy_pack="<<afterpack
             <<" survivors="<<left<<'\n';
}
