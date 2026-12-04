#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using Bits=uint32_t;
using Graph=std::array<Bits,17>;
using Triple=std::array<int,3>;
constexpr Bits all=(1<<17)-1;
int alpha(const Graph& graph,Bits set) {
    int alone=0;
    while(set){
        int pick=-1,mx=0;
        for(Bits q=set;q;q&=q-1){int i=std::countr_zero(q);int d=std::popcount(graph[i]&set);
            if(d>mx){mx=d;pick=i;}}
        if(mx==0)return alone+std::popcount(set);
        if(mx==1){
            int endpoints=0;for(Bits q=set;q;q&=q-1)endpoints+=(graph[std::countr_zero(q)]&set)!=0;
            return alone+std::popcount(set)-endpoints/2;
        }
        Bits next=set&~(1u<<pick);
        return alone+std::max(alpha(graph,next),1+alpha(graph,next&~graph[pick]));
    }
    return alone;
}
struct Seed {std::array<Graph,17> links{};std::array<int,17> degree{};};
Seed parse(const std::string& s,const std::vector<Triple>& triples){
    Seed out;int b=0,e=0;
    for(auto it=s.rbegin();it!=s.rend();++it,b+=4){
        unsigned d=*it<='9'?*it-'0':*it-'a'+10;
        while(d){
            auto [x,y,z]=triples.at(b+std::countr_zero(d));d&=d-1;++e;
            for(auto [a,i,j]:{Triple{x,y,z},Triple{y,x,z},Triple{z,x,y}}){
                out.links[a][i]|=1u<<j;out.links[a][j]|=1u<<i;++out.degree[a];
            }
        }
    }
    if(e!=405)throw std::runtime_error("wrong seed");return out;
}
uint32_t mix(uint32_t x){x^=x>>16;x*=0x7feb352d;x^=x>>15;x*=0x846ca68b;return x^(x>>16);}
