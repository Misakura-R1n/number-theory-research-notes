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
    std::array<Graph,4> assigned{};int centers[4];Bits rem=T;
    for(int x=0;x<k;x++){centers[x]=std::countr_zero(rem);rem&=rem-1;}
    for(Bits i0=R;i0;i0&=i0-1){
        int i=std::countr_zero(i0);
        for(Bits j0=i0&(i0-1);j0;j0&=j0-1){
            int j=std::countr_zero(j0);unsigned cand=0;
            for(int q=0;q<k;q++)if(seed.links[centers[q]][i]&(1u<<j))cand|=1u<<q;
            if(!cand)continue;
            auto h=mix(i*331+j*1987+attempt*17497);int n=h%std::popcount(cand);
            while(n--)cand&=cand-1;
            auto &g=assigned[std::countr_zero(cand)];g[i]|=1u<<j;g[j]|=1u<<i;
        }
    }
    int b=r*(r-1)/2+k*(k-1)+r*k;
    for(int i=0;i<k;i++)b+=alpha(assigned[i],R);
    return b;
}
int main(int argc,char**v){
    if(argc<6)return 2;int k=std::stoi(v[2]),tries=std::stoi(v[3]),first=std::stoi(v[4]),num=std::stoi(v[5]);
    std::ifstream in(v[1]);int r=17-k,goal=169-r;long long cases=0,star=0,pass=0,surv=0;
    std::string prefix="cover-"+std::to_string(r)+"-"+std::to_string(first)+"-"+std::to_string(num);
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
