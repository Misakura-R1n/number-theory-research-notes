#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Mask=std::array<uint8_t,57>;
using Triple=std::array<int,3>;
struct Certificate {int denominator;std::vector<std::pair<int,int>> multipliers;};
struct Count {int rows=0, high_pair=0, packing=0, weighted=0;};
Mask decode(std::string hex) {
    Mask value{};
    if(hex.size()>114)throw std::runtime_error("invalid 15-point hex string");
    int j=0;
    for(auto it=hex.rbegin();it!=hex.rend();it++,j++){
        int d=*it<='9'?*it-'0':*it-'a'+10;
        if(d<0||d>=16)throw std::runtime_error("invalid hex digit");
        value[56-j/2]|=d<<(4*(j&1));
    }
    return value;
}
bool has(const Mask& row,int i){return (row[56-i/8]>>(i%8))&1;}
int main(int argc,char**argv) {
    if(argc<3||argc>4){std::cerr<<"usage: verify15 catalogue.bin duals.txt [strong]\n";return 2;}
    bool strong=argc==4&&std::string(argv[3])=="strong";
    std::ifstream certificates(argv[2]),catalogue(argv[1],std::ios::binary);
    if(!certificates||!catalogue)throw std::runtime_error("input file unavailable");
    std::map<Mask,Certificate> supplied;
    std::string hex;int D,n;
    while(certificates>>hex>>D>>n){
        if(D<=0||D>1000000||n<0||n>455)throw std::runtime_error("invalid denominator/count");
        Certificate proof{D,{}};
        for(int i=0;i<n;i++){int j,w;certificates>>j>>w;if(j<0||j>=455||w<=0||w>1000000)throw std::runtime_error("invalid row");
            proof.multipliers.emplace_back(j,w);}
        if(!supplied.emplace(decode(hex),std::move(proof)).second)throw std::runtime_error("duplicate core");
    }
    int id=0;int pairs[15][15]{};
    for(int x=0;x<15;x++)for(int y=x+1;y<15;y++)pairs[x][y]=id++;
    std::vector<Triple> trip;
    for(int x=0;x<15;x++)for(int y=x+1;y<15;y++)for(int z=y+1;z<15;z++)
        trip.push_back({pairs[x][y],pairs[y][z],pairs[x][z]});
    std::array<Count,4> by_n{};Mask row{};
    while(catalogue.read(reinterpret_cast<char*>(row.data()),row.size())){
        if(row.front()&128)throw std::runtime_error("high input bit set");
        std::array<int,105> degree{};std::array<int,455> present{};int e=0;
        for(int i=0;i<455;i++)if(has(row,i)){
            present[e++]=i;for(int p:trip[i])++degree[p];
        }
        if(e<272||e>275)throw std::runtime_error("wrong catalogue edge count");
        auto &count=by_n[e-272];++count.rows;
        if(e>273)continue;
        if(*std::max_element(degree.begin(),degree.end())>10){++count.high_pair;continue;}
        int needed=strong?729-2*e:3*(334-e);
        std::array<int,105> cap{};int total=0;
        for(int i=0;i<105;i++){cap[i]=std::min(3,10-degree[i]);total+=cap[i];}
        // Each pair from a selected old edge can charge its unused capacity just once.
        std::array<bool,105> used{};
        for(int gain=3;gain>0;--gain)for(int i=0;i<e;i++){
            auto [a,b,c]=trip[present[i]];
            if(cap[a]+cap[b]+cap[c]-6==gain&&!used[a]&&!used[b]&&!used[c]){
                used[a]=used[b]=used[c]=true;total-=gain;
            }
        }
        if(total<needed){++count.packing;continue;}
        auto found=supplied.find(row);if(found==supplied.end())throw std::runtime_error("missing dual");
        auto& proof=found->second;std::array<int64_t,105> covered{};int64_t upper=0;
        for(auto [j,w]:proof.multipliers){
            if(!has(row,j))throw std::runtime_error("multiplier on absent triple");
            upper+=6LL*w;
            for(int p:trip[j])covered[p]+=w;
        }
        for(int i=0;i<105;i++)upper+=cap[i]*std::max<int64_t>(0,proof.denominator-covered[i]);
        if(upper>=int64_t(needed)*proof.denominator)throw std::runtime_error("nonstrict exclusion");
        supplied.erase(found);++count.weighted;
    }
    if(catalogue.gcount()!=0||!supplied.empty())throw std::runtime_error("catalogue/certificate length mismatch");
    std::array<int,4> expected{1861119,23712,280,8};
    for(int i=0;i<4;i++){
        auto x=by_n[i];if(x.rows!=expected[i])throw std::runtime_error("unexpected row count");
        std::cout<<i+272<<" rows "<<x.rows<<", high pair "<<x.high_pair<<", disjoint bound "<<x.packing<<", weighted bound "<<x.weighted<<"\n";
    }
    std::cout<<"VERIFIED\n";
}
