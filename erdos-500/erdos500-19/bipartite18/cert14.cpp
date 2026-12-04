// One independently checkable pair or old triple per row, in original catalogue order.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
struct T {int i,j,k,u,v,w;};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[2],std::ios::binary);
    if(!in||!out)return 2;
    int pi[14][14]{},pc=0;
    for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)pi[i][j]=pc++;
    std::vector<T> ts;
    for(int i=0;i<14;++i)for(int j=i+1;j<14;++j)for(int k=j+1;k<14;++k)
        ts.push_back({i,j,k,pi[i][j],pi[i][k],pi[j][k]});
    long long pairs=0,triples=0,other=0;
    std::string h;
    while(in>>h){
        uint8_t deg[91]{};
        uint16_t present[364];int ne=0;
        std::size_t r=0;
        for(auto it=h.rbegin();it!=h.rend();++it,r+=4){
            unsigned n=(*it<='9'? *it-'0': *it-'a'+10);
            while(n){
                auto bit=r+std::countr_zero(n);n&=n-1;
                T t=ts.at(bit);
                present[ne++]=static_cast<uint16_t>(bit);
                ++deg[t.u];++deg[t.v];++deg[t.w];
            }
        }
        if(ne<218||ne>220)return 3;
        uint16_t witness=0xffff;
        for(int i=0;i<91;++i)if(deg[i]<5){witness=i;++pairs;break;}
        if(witness==0xffff){
            for(int k=0;k<ne;k++){
                auto j=present[k];auto t=ts[j];
                if(deg[t.u]+deg[t.v]+deg[t.w]<18){witness=91+j;++triples;break;}
            }
        }
        if(witness==0xffff)++other;
        out.put(witness&255);out.put(witness>>8);
    }
    std::cout<<"pairs="<<pairs<<" triples="<<triples<<" other="<<other<<"\n";
}
