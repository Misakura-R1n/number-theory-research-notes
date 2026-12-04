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
int bound(const Seed& seed,Bits R,Bits T,int attempt) {
    int r=std::popcount(R),k=17-r;
    unsigned rng=mix(T*1471+attempt+1);auto next=[&](){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;};
    auto select=[&](Bits mask){int j=next()%std::popcount(mask);while(j--)mask&=mask-1;return std::countr_zero(mask);};
    int centers[4];Bits rem=T;
    for(int c=0;c<k;c++){auto v=select(rem);centers[c]=v;rem^=1u<<v;}
    Bits stars[4]={R,R,R,R};int savings=0;
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
        int u=centers[i],v=centers[j];Bits opts=seed.links[u][v]&stars[i]&stars[j];
        if(!opts)continue;
        auto a=select(opts);stars[i]^=1u<<a;stars[j]^=1u<<a;savings+=2;
    }
    Graph used{};
    for(int c=0;c<k;c++){
        int x=centers[c];const auto& G=seed.links[x];
        Bits old=stars[c];Bits cliques[17]{};int count=0;
        // Greedy coloring of the complement: each color is a clique in the available link graph.
        while(old){
            Bits choose=0;int best=0;
            for(Bits f=old;f;f&=f-1){
                int v=std::countr_zero(f),seen=0;Bits permitted=G[v]&~used[v];
                for(int j=0;j<count;j++)seen+=(cliques[j]&~permitted)!=0;
                int priority=32*seen+std::popcount(old&~permitted);
                if(priority>best){best=priority;choose=1u<<v;}
                else if(priority==best)choose|=1u<<v;
            }
            int v=select(choose);unsigned feasible=0;Bits permitted=G[v]&~used[v];
            for(int j=0;j<count;j++)if(!(cliques[j]&~permitted))feasible|=1u<<j;
            int j=feasible?select(feasible):count++;
            cliques[j]|=1u<<v;old^=1u<<v;
        }
        savings+=std::popcount(stars[c])-count;
        for(int j=0;j<count;j++)for(Bits f=cliques[j];f;f&=f-1){
            int v=std::countr_zero(f);used[v]|=cliques[j]^(1u<<v);
        }
    }
    return r*(r-1)/2+k*(k-1)+2*r*k-savings;
}
int main(int argc,char**v){
    if(argc<6)return 2;int k=std::stoi(v[2]),tries=std::stoi(v[3]),first=std::stoi(v[4]),num=std::stoi(v[5]);
    std::ifstream in(v[1]);int r=17-k,goal=169-r;long long cases=0,star=0,pass=0,surv=0;
    std::string prefix="cliques-"+std::to_string(r)+"-"+std::to_string(first)+"-"+std::to_string(num);
    std::ofstream left(prefix+"-left.txt"),witness(prefix+"-proof.bin",std::ios::binary);
    std::vector<Triple> triples;for(int a=0;a<17;a++)for(int b=a+1;b<17;b++)for(int c=b+1;c<17;c++)triples.push_back({a,b,c});
    std::vector<Bits> complements;for(Bits t=0;t<=all;t++)if(std::popcount(t)==k)complements.push_back(t);
    std::string s;int i=-1;
    while(in>>s){++i;if(i<first)continue;if(i>=first+num)break;Seed B=parse(s,triples);
        for(auto T:complements){
            Bits R=all^T;++cases;
            int trial=-1;
            for(Bits q=R;q;q&=q-1){
                int x=std::countr_zero(q);
                if(B.degree[x]+33-r+1<89){trial=-2;break;}
            }
            if(trial==-2){++star;witness.put(254);continue;}
            for(int a=0;a<tries;a++)if(bound(B,R,T,a)<goal){trial=a;break;}
            if(trial<0){++surv;left<<i<<" "<<T<<"\n";witness.put(255);}
            else{++pass;witness.put(trial);}
        }
    }
    std::cout<<"r "<<r<<" total "<<cases<<" star "<<star<<" graph inequalities "<<pass<<" left "<<surv<<"\n";
}
