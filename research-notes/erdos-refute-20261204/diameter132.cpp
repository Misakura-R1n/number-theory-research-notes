#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

// Normalize a diameter to [(0,0),(a,b)] in one Weyl chamber. A superset of
// each candidate is the intersection of the two closed lattice disks.
using Mask=__uint128_t;
int firstbit(Mask x){uint64_t lo=x;return lo?std::countr_zero(lo):64+std::countr_zero(uint64_t(x>>64));}
int countbits(Mask x){return std::popcount(uint64_t(x))+std::popcount(uint64_t(x>>64));}
using Point=std::pair<int,int>;
struct Search {
    bool triangle; int minimum;
    int diameter,order;
    std::vector<Point> pts;
    unsigned char dist[128][128]{};
    Mask adjacent[128][100]{},valid[128]{};
    uint64_t nodes=0,good=0;
    int norm(int x,int y)const {return x*x+y*y+(triangle?x*y:0);}
    void run(int a,int b){
        diameter=norm(a,b); pts={{0,0},{a,b}};
        int bound=2*int(std::sqrt(diameter))+2;
        for(int x=-bound;x<=bound;x++)for(int y=-bound;y<=bound;y++)
            if((x||y)&&(x!=a||y!=b)&&norm(x,y)<=diameter&&norm(x-a,y-b)<=diameter)pts.push_back({x,y});
        order=pts.size(); if(order>127){std::cout<<"oversize "<<diameter<<' '<<a<<' '<<b<<' '<<order<<'\n';return;}
        std::sort(pts.begin()+2,pts.end(),[&](Point u,Point v){
            auto score=[&](Point t){return norm(2*t.first-a,2*t.second-b);};return score(u)>score(v);
        });
        std::array<unsigned short,100> possible{},fixed{};
        for(int i=0;i<order;i++)for(int j=0;j<i;j++){
            int d=norm(pts[i].first-pts[j].first,pts[i].second-pts[j].second);
            dist[i][j]=dist[j][i]=std::min(d,99);
            if(d>diameter)continue;
            valid[i]|=Mask(1)<<j;valid[j]|=Mask(1)<<i;
            adjacent[i][d]|=Mask(1)<<j;adjacent[j][d]|=Mask(1)<<i;
            ++possible[d];
        }
        fixed[diameter]=1;
        dfs(3,((Mask(1)<<order)-1)^3,possible,fixed);
        std::cout<<(triangle?"tri":"sq")<<' '<<diameter<<' '<<a<<' '<<b<<' '<<order<<' '<<nodes<<' '<<good<<'\n'<<std::flush;
    }
    void remove(Mask vertices,Mask others,std::array<unsigned short,100>& possible){
        for(;vertices;vertices&=vertices-1){int i=firstbit(vertices);Mask x=Mask(1)<<i; others&=~x;
            for(Mask v=others&valid[i];v;v&=v-1)--possible[dist[i][firstbit(v)]];
        }
    }
    void dfs(Mask fixed,Mask optional,std::array<unsigned short,100> possible,std::array<unsigned short,100> cnt){
        ++nodes;
        int n=countbits(fixed),minsize=std::max(n,minimum);Mask impossible=0;
        do {
            impossible=0;
            if(n+countbits(optional)<minimum)return;
            for(int d=1;d<diameter;d++)if(possible[d]&&possible[d]<=minsize){
                if(cnt[d])return;
                for(Mask fs=fixed;fs;fs&=fs-1)impossible|=adjacent[firstbit(fs)][d]&optional;
            }
            if(impossible){remove(impossible,fixed|optional,possible); optional&=~impossible;}
        }while(impossible);
        if(!optional){
            for(int d=1;d<diameter;d++)if(cnt[d]&&cnt[d]<=n)return;
            ++good;std::cout<<"HIT";for(Mask v=fixed;v;v&=v-1){auto [x,y]=pts[firstbit(v)];std::cout<<' '<<x<<','<<y;}std::cout<<'\n'<<std::flush;return;
        }
        int i=firstbit(optional); Mask x=Mask(1)<<i,rest=optional&~x;
        auto without=possible; remove(x,fixed|optional,without); dfs(fixed,rest,without,cnt);
        Mask bad=rest&~valid[i];remove(bad,fixed|optional,possible);
        for(Mask v=fixed;v;v&=v-1)++cnt[dist[i][firstbit(v)]];
        dfs(fixed|x,rest&~bad,possible,cnt);
    }
};
int main(int argc,char** argv){int low=argc>1?std::atoi(argv[1]):1,high=argc>2?std::atoi(argv[2]):40,minn=argc>3?std::atoi(argv[3]):7;
    if(high>=100)return 2;
    for(bool tri:{false,true})for(int a=1;a*a<=high;a++)for(int b=0;b<=a;b++){Search q{tri,minn};int d=q.norm(a,b);if(low<=d&&d<=high)q.run(a,b);}
}
