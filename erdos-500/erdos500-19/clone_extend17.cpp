#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

constexpr unsigned all=(1u<<17)-1;
using Link=std::array<unsigned,17>;
struct Candidate {Link link;int size,source;unsigned extra;};
unsigned solve(const Link& g,unsigned p) {
    if(!p)return 0;
    unsigned chosen=0;
    while(p){
        int best=-1;unsigned b=0;
        for(unsigned t=p;t;t&=t-1){int j=std::countr_zero(t);
            int deg=std::popcount(p&g[j]);if(deg>best){best=deg;b=1u<<j;}
        }
        if(best==0)return chosen|p;
        if(best==1){
            unsigned w=g[std::countr_zero(b)]&p;
            if(std::popcount(w)!=1)throw 1;
            chosen|=b;p&=~(b|w);
        }else{
            unsigned with=b|solve(g,p&~(b|g[std::countr_zero(b)]));
            if(std::popcount(with)>=std::popcount(p)-1)return chosen|with;
            unsigned without=solve(g,p^b);
            return chosen|(std::popcount(with)>=std::popcount(without)?with:without);
        }
    }
    return chosen;
}
void maximal(const Link& g,unsigned cur,unsigned p,unsigned x,std::vector<unsigned>&out){
    if(!p && !x){out.push_back(cur);return;}
    unsigned any=p|x;
    if(!any)return;
    int pivot=std::countr_zero(any);
    unsigned branch=p&(g[pivot]|(1u<<pivot));
    while(branch){
        unsigned bit=branch&-branch;branch^=bit;int u=std::countr_zero(bit);
        unsigned allowed=all&~(g[u]|bit);
        maximal(g,cur|bit,p&allowed,x&allowed,out);
        p^=bit;x|=bit;
    }
}
bool bit_at(const std::string&s,int i){
    int idx=int(s.size())-1-i/4;if(idx<0)return false;char h=s[idx];
    return ((h<='9'?h-'0':10+h-'a')>>(i%4))&1;
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    std::ifstream file(argv[1]);std::ofstream output(argv[2]);std::string line;
    while(file>>line){std::array<Link,17> L{};std::array<int,17> degree{};
        int t=0;for(int i=0;i<17;++i)for(int j=i+1;j<17;++j)for(int k=j+1;k<17;++k,++t)if(bit_at(line,t)){
            L[i][j]|=1<<k;L[i][k]|=1<<j;L[j][i]|=1<<k;L[j][k]|=1<<i;L[k][i]|=1<<j;L[k][j]|=1<<i;
            ++degree[i];++degree[j];++degree[k];
        }
        std::vector<Candidate> pool;
        for(int i=0;i<17;++i){
            std::vector<unsigned> masks;maximal(L[i],0,all^(1u<<i),0,masks);
            for(unsigned s:masks){Link g=L[i];g[i]=s;
                for(int j=0;j<17;++j)if(s>>j&1)g[j]|=1<<i;
                pool.push_back({g,degree[i]+std::popcount(s),i,s});}
        }
        std::sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.size>b.size;});
        int best=0;Candidate a{},b{};unsigned win=0;
        for(unsigned i=0;i<pool.size();++i)for(unsigned j=i;j<pool.size();++j){
            int prefix=405+pool[i].size+pool[j].size;if(prefix+17<=best)break;
            Link inter;for(int v=0;v<17;++v)inter[v]=pool[i].link[v]&pool[j].link[v];
            unsigned ans=solve(inter,all);int got=prefix+std::popcount(ans);
            if(got>best){best=got;a=pool[i];b=pool[j];win=ans;}
        }
        output<<line<<" "<<pool.size()<<" "<<best<<" "<<a.source<<" "<<a.extra<<" "<<b.source<<" "<<b.extra<<" "<<win<<std::endl;
        if(best>=574){std::cout<<"candidate "<<best<<"\n";return 0;}
    }
    return 0;
}

