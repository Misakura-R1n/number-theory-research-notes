#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

int main(int argc,char**argv){
    if(argc<3 || argc>5)return 1;
    int k=std::stoi(argv[1]);if(k<2 || k>5)return 2;
    std::ofstream output(argv[2]);
    std::vector<std::array<int,2>> pairs;
    std::vector<std::array<int,3>> triples;
    int cnt=1;std::vector<int> pow3;
    for(int i=0;i<k;++i)for(int j=i+1;j<k;++j){
        pairs.push_back({i,j});pow3.push_back(cnt);cnt*=3;
        for(int h=j+1;h<k;++h)triples.push_back({i,j,h});
    }
    int lim=1<<triples.size();
    std::vector<std::vector<unsigned char>> covered(cnt,std::vector<unsigned char>(lim));
    std::vector<int> sinks(cnt),possible(cnt),eligible(cnt),arc_mask(cnt);
    long long containers=0,states=0,missed=0,maximal_missed=0;
    std::vector<bool> is_container(cnt);
    for(int code=0;code<cnt;++code){
        int adj[5]{},oriented[5]{},c=code,nonzero=0;
        for(unsigned j=0;j<pairs.size();++j,c/=3) {
            int val=c%3;auto [x,y]=pairs[j];if(!val)continue;
            nonzero|=1<<j;oriented[x]|=1<<y;oriented[y]|=1<<x;
            if(val==1)adj[x]|=1<<y;else adj[y]|=1<<x;
        }
        bool good=true;int solo=0,sink=0,can=0,included=0,vertices=(1<<k)-1;
        for(int i=0;i<k;++i) {
            if(!adj[i])sink|=1<<i;
            if((oriented[i]|(1<<i))==vertices)solo|=1<<i;
            for(int j=i+1;j<k;++j)if(!(oriented[i]>>j&1) && oriented[i]!=oriented[j])good=false;
        }
        if(argc>=4)for(int a=0;a<k;++a)for(int b=0;b<k;++b)if(adj[a]>>b&1)
            for(int x=a+1;x<k;++x)if((adj[b]>>x&1) && !(oriented[a]>>x&1))
                for(int y=b+1;y<k;++y)if((adj[x]>>y&1) && (adj[y]>>a&1) && !(oriented[b]>>y&1))good=false;
        for(unsigned h=0;h<triples.size();++h) {
            auto [x,y,z]=triples[h];int t=(1<<x)|(1<<y)|(1<<z);
            bool fork=false,iso=false;
            for(int i:{x,y,z}){if(std::popcount(unsigned(t&adj[i]))>=2)fork=true;if(!(t&oriented[i]))iso=true;}
            if(!fork)can|=1<<h;
            if(!fork && !iso)included|=1<<h;
        }
        arc_mask[code]=nonzero;sinks[code]=sink;possible[code]=can;eligible[code]=included;
        is_container[code]=good;
        if(good)++containers;
    }
    for(int c=0;c<cnt;++c)if(is_container[c]){
        int nonzero=arc_mask[c],sing=0;
        for(int i=0;i<k;++i) {
            bool standalone=true;
            for(unsigned j=0;j<pairs.size();++j)if((i==pairs[j][0] || i==pairs[j][1]) && !(nonzero>>j&1))standalone=false;
            if(standalone)sing|=1<<i;
        }
        for(int drop=nonzero;;drop=(drop-1)&nonzero) {
            int t=c;
            for(int d=drop;d;d&=d-1){int j=std::countr_zero(unsigned(d));t-=((c/pow3[j])%3)*pow3[j];}
            if(!(sinks[t]&~sing))covered[t][eligible[c]]=1;
            if(!drop)break;
        }
    }
    std::vector<int> tetra;
    for(int vs=0;vs<(1<<k);++vs)if(std::popcount(unsigned(vs))==4){
        int q=0;for(unsigned j=0;j<triples.size();++j){
            auto [x,y,z]=triples[j];if((vs>>x&1)&&(vs>>y&1)&&(vs>>z&1))q|=1<<j;
        }tetra.push_back(q);
    }
    std::vector<unsigned char> admissible(lim,true);
    for(int m=0;m<lim;++m)for(int q:tetra)if((m&q)==q)admissible[m]=false;
    for(int t=0;t<cnt;++t){
        for(unsigned j=0;j<triples.size();++j)for(int m=0;m<lim;++m)if(m>>j&1)
            covered[t][m^(1<<j)]|=covered[t][m];
        for(int m=possible[t];;m=(m-1)&possible[t]) {
            if(admissible[m]){
                ++states;
                if(!covered[t][m]) {
                    ++missed;bool maximal=true;
                    for(int b=possible[t]&~m;b;b&=b-1)if(admissible[m|(b&-b)])maximal=false;
                    if(maximal && argc==5)for(unsigned j=0;j<pairs.size();++j)if(!(arc_mask[t]>>j&1)){
                        auto [a,b]=pairs[j];
                        if(!(sinks[t]>>a&1) && !(m&~possible[t+pow3[j]]))maximal=false;
                        if(!(sinks[t]>>b&1) && !(m&~possible[t+2*pow3[j]]))maximal=false;
                    }
                    if(maximal){++maximal_missed;if(argc==5 || maximal_missed<=1000)output<<t<<" "<<m<<"\n";}
                }
            }
            if(!m)break;
        }
    }
    std::cout<<"k="<<k<<" containers="<<containers<<" legal="<<states<<" not embedded="<<missed<<" transversal maximal misses="<<maximal_missed<<"\n";
}
