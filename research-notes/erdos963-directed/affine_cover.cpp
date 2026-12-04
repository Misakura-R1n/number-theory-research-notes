// Check fixed cardinality obstructions for every positive arithmetic progression
// of a given length. Each emitted binary certificate only lists six-set masks.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_set>
#include <vector>

using Mask=std::uint64_t;
using Edge=std::array<int,6>;

bool dissociated(const Edge &e,int a,int b) {
    std::array<int,64> sums{};
    for(unsigned idx=1;idx<64;idx++) {
        const auto j=std::countr_zero(idx);
        sums[idx]=sums[idx&(idx-1)]+a+b*e[j];
    }
    std::sort(sums.begin(),sums.end());
    return std::adjacent_find(sums.begin(),sums.end())==sums.end();
}

bool find_hitting_set(const std::vector<Mask>& edges, Mask removed,Mask fixed,
                      int left, size_t first,Mask &witness,std::uint64_t &nodes) {
    ++nodes;
    for(;first<edges.size();++first)if(!(removed&edges[first]))break;
    if(first==edges.size()){witness=removed;return true;}
    if(!left)return false;
    Mask choices=edges[first]&~fixed;
    for(;choices;choices&=choices-1) {
        auto bit=choices&-choices;
        if(find_hitting_set(edges,removed|bit,fixed,left-1,first+1,witness,nodes))return true;
        fixed|=bit;
    }
    return false;
}

bool append_edges(const std::vector<int>& pool,int a,int b,std::mt19937 &rng,
              std::vector<Mask>& edges,std::unordered_set<Mask>& known) {
    std::vector<int> v=pool;
    std::shuffle(v.begin(),v.end(),rng);
    int count=0;
    for(int i=0;i<(int)v.size();++i)for(int j=i+1;j<(int)v.size();++j)
    for(int k=j+1;k<(int)v.size();++k)for(int l=k+1;l<(int)v.size();++l)
    for(int m=l+1;m<(int)v.size();++m)for(int n=m+1;n<(int)v.size();++n) {
        Edge e{v[i],v[j],v[k],v[l],v[m],v[n]};
        Mask mask=0;for(auto x:e)mask|=Mask(1)<<x;
        if(known.contains(mask)||!dissociated(e,a,b))continue;
        known.insert(mask);edges.push_back(mask);
        if(++count==80)return true;
    }
    return count>0;
}

int main(int argc,char**argv) {
    if(argc<4)return 2;
    const int N=std::atoi(argv[1]),target=std::atoi(argv[2]);
    if(N<target||target<6||N>63)return 2;
    std::ofstream cert(argv[3],std::ios::binary);
    cert.write((char*)&N,4);cert.write((char*)&target,4);
    std::vector<std::pair<int,int>> shifts{{2*N+1,1}};
    for(int b=1;b<=4;++b)for(int a=1;a<=2*(N-1);++a)
        if(std::gcd(a,b)==1)shifts.push_back({a,b});
    std::mt19937 rng(478963);
    std::uint64_t total_nodes=0;unsigned total_edges=0;
    for(auto [a,b]:shifts) {
        std::vector<Mask> edges;
        std::unordered_set<Mask> known;
        std::uint64_t nodes=0;
        Mask removed=0;
        while(find_hitting_set(edges,0,0,N-target,0,removed,nodes)) {
            std::vector<int> pool;
            for(int j=0;j<N;++j)if(!(removed&(Mask(1)<<j)))pool.push_back(j);
            if(!append_edges(pool,a,b,rng,edges,known)) {
                std::cout<<"CANDIDATE "<<a<<"/"<<b<<" offsets";
                for(auto x:pool)std::cout<<' '<<x;
                std::cout<<std::endl;return 1;
            }
            std::shuffle(edges.begin(),edges.end(),rng);
        }
        const unsigned count=edges.size();
        cert.write((char*)&a,4);cert.write((char*)&b,4);cert.write((char*)&count,4);
        cert.write((char*)edges.data(),sizeof(Mask)*count);
        total_nodes+=nodes;total_edges+=count;
        std::cout<<a<<' '<<b<<' '<<edges.size()<<' '<<nodes<<'\n';
    }
    std::cout<<"ALL "<<shifts.size()<<" cases "<<total_edges<<" hyperedges "<<total_nodes
             <<" search nodes"<<std::endl;
}
