#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
struct Inequality { std::array<int,3> p; int bound; };
using Row=std::array<unsigned char,46>;
bool satisfiable(const std::vector<Inequality>& constraints, std::array<int,91>& y, int left) {
    for (const auto& inequality:constraints) {
        auto [i,j,k]=inequality.p;
        int needed=inequality.bound-y[i]-y[j]-y[k];
        if (needed<=0) continue;
        if(needed>left) return false;
        for(int p:inequality.p) {
            ++y[p];bool works=satisfiable(constraints,y,left-1);--y[p];
            if(works) return true;
        }
        return false;
    }
    return true;
}
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    std::array<std::array<int,14>,14> pair{};
    int id=0;
    for(int i=0;i<14;++i)for(int j=0;j<14;++j)if(i<j)pair[i][j]=id++;
    std::vector<std::array<int,3>> triples;
    for(int a=0;a<14;++a)for(int b=a+1;b<14;++b)for(int c=b+1;c<14;++c)
        triples.push_back({pair[a][b],pair[b][c],pair[a][c]});
    std::ifstream candidates(argv[2]);std::set<Row> expected;
    int stage;std::string hx;
    while(candidates>>stage>>hx) {
        Row row{};
        for(size_t j=0;j<hx.size();++j) {
            char h=hx[hx.size()-1-j];
            unsigned digit=h<='9'?h-'0':h-'a'+10;
            row[45-j/2]|=digit<<(4*(j%2));
        }
        if(!expected.insert(row).second)return 3;
    }
    if(expected.size()!=3092) return 4;
    std::ifstream input(argv[1],std::ios::binary);
    Row row{};size_t total=0,valid=0;
    while(input.read(reinterpret_cast<char*>(row.data()),row.size())) {
        ++total;
        int degrees[91]{};
        std::vector<std::array<int,3>> present;
        for(size_t i=0;i<triples.size();++i)if(row[45-i/8]&(1<<(i%8))) {
            present.push_back(triples[i]);
            for(int pair:triples[i])++degrees[pair];
        }
        std::array<int,91> y{};int left=3;
        for(int p=0;p<91;++p)if(degrees[p]<5) {y[p]=5-degrees[p];left-=y[p];}
        if(left<0)continue;
        std::vector<Inequality> constraints;
        for(const auto& p:present){
            int bound=18-degrees[p[0]]-degrees[p[1]]-degrees[p[2]];
            if(bound>y[p[0]]+y[p[1]]+y[p[2]])constraints.push_back({p,bound});
        }
        if(!satisfiable(constraints,y,left))continue;
        if(expected.erase(row)!=1)return 5;
        ++valid;
    }
    if(input.gcount()!=0||!expected.empty()||total!=2922706||valid!=3092)return 6;
    std::cout<<"Independent exact recursion: "<<total<<" rows; feasible IDs match all "<<valid<<" SAT entries.\n";
}
