#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

// Enumerate the subsets of a lattice patch by Gray code. The current histogram
// is for unordered pairs, exactly one half of Lean's offDiag counts.
void search(const std::string& name, const std::vector<std::pair<int,int>>& pts, bool triangular) {
    const unsigned size=pts.size();
    std::array<std::array<unsigned,32>,32> distance{};
    std::vector<int> lengths;
    for(unsigned i=0;i<size;i++) for(unsigned j=0;j<i;j++) {
        int x=pts[i].first-pts[j].first,y=pts[i].second-pts[j].second;
        int square=x*x+y*y+(triangular?x*y:0);
        auto it=std::find(lengths.begin(),lengths.end(),square);
        if(it==lengths.end()){lengths.push_back(square);it=lengths.end()-1;}
        distance[i][j]=distance[j][i]=it-lengths.begin();
    }
    std::array<unsigned,128> mult{};
    std::array<unsigned,33> best,example,covered{};
    best.fill(100); example.fill(0);
    unsigned set=0,n=0;
    for(unsigned t=1;t<(1U<<size);++t){
        unsigned v=std::countr_zero(t),mask=1U<<v,old=set&~mask;
        bool add=(set&mask)==0;
        for(unsigned it=old;it;it&=it-1){
            unsigned u=std::countr_zero(it);
            if(add) ++mult[distance[u][v]]; else --mult[distance[u][v]];
        }
        set^=mask;
        n=std::popcount(set);
        if(n<4)continue;
        unsigned low=0;
        for(unsigned i=0;i<lengths.size();++i)if(mult[i]&&mult[i]<=n)++low;
        ++covered[n];
        if(low<best[n]){best[n]=low;example[n]=set;}
    }
    for(unsigned i=4;i<=size;++i)std::cout<<name<<' '<<i<<' '<<covered[i]<<' '<<best[i]<<' '<<example[i]<<'\n';
}
int main(){
    std::vector<std::pair<int,int>> box,hex;
    for(int x=0;x<5;x++)for(int y=0;y<5;y++)box.push_back({x,y});
    for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)if(std::abs(x+y)<=2)hex.push_back({x,y});
    search("square5x5",box,false); search("triangle5x5",box,true); search("hexagon_r2",hex,true);
}
