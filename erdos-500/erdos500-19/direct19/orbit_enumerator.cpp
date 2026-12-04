#include "csp_seed.hpp"
int main(int argc,char**argv){
    if(argc!=3)return 2;int k0=std::stoi(argv[1]);
    std::ifstream gs("generators.txt"),seeds("seeds17.txt");std::ofstream out(argv[2]);
    std::string s;int seedid=0;long long n=0;int lo=99999,high=0;
    std::vector<Triple> ts;for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)for(int k=j+1;k<17;k++)ts.push_back({i,j,k});
    std::vector<Bits> sets;for(Bits t=0;t<=all;t++)if(std::popcount(t)==k0)sets.push_back(t);
    while(seeds>>s){
        auto G=parse(s,ts);int k;gs>>k;std::vector<Graph> maps(k);
        for(auto& p:maps){for(auto &v:p)gs>>v;
            for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)for(int z=j+1;z<17;z++)
                if(((G.links[i][j]>>z)^(G.links[p[i]][p[j]]>>p[z]))&1)throw std::runtime_error("invalid generator");
        }
        std::vector<unsigned char> seen(all+1);std::vector<Bits> Q;int group=0;
        for(Bits t:sets)if(!seen[t]){
            seen[t]=1;Q={t};
            for(size_t q=0;q<Q.size();q++)for(const auto& p:maps){
                Bits perm=0;for(Bits e=Q[q];e;e&=e-1)perm|=1u<<p[std::countr_zero(e)];
                if(!seen[perm]){Q.push_back(perm);seen[perm]=1;}
            }
            out<<seedid<<" "<<t<<" "<<Q.size()<<"\n";++group;
        }
        n+=group;lo=std::min(lo,group);high=std::max(high,group);++seedid;
    }
    std::cout<<"orbits "<<n<<", min "<<lo<<", max "<<high<<" for "<<seedid<<" seeds\n";
}
