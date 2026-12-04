#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>

using U=std::uint64_t;
U scramble(U x){
    x+=0x9e3779b97f4a7c15ull;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;
    x=(x^(x>>27))*0x94d049bb133111ebull;
    return x^(x>>31);
}
int main(int argc,char**argv){
    if(argc!=5)return 1;int limit=std::stoi(argv[1]),lo=std::stoi(argv[2]),hi=std::stoi(argv[3]);
    if(limit<=0 || lo<1 || lo>hi)return 2;
    int end=limit+hi;std::vector<bool> composite(end+1),power(end+1);
    for(int p=2;p<=end;++p)if(!composite[p]){
        if(p<=end/p)for(int j=p*p;j<=end;j+=p)composite[j]=true;
        for(std::int64_t q=p;q<=end;q*=p)power[q]=true;
    }
    std::vector<U> sig(end+1);
    for(int q=lo+1;q<=end;++q)if(power[q]){U h=scramble(q);for(int j=q;j<=end;j+=q)sig[j]^=h;}
    std::size_t capacity=std::bit_ceil(2ull*(limit+1));
    std::vector<U> keys(capacity);std::vector<std::uint32_t> first(capacity);std::vector<std::uint16_t> generation(capacity);
    std::ofstream out(argv[4]);auto start=std::chrono::steady_clock::now();
    long long near=0,matches=0;
    for(int k=lo;k<=hi;++k){
        if(k>lo && power[k]){U h=scramble(k);for(int j=k;j<=end;j+=k)sig[j]^=h;}
        std::uint16_t epoch=1+(k-lo)%65000;if(epoch==1 && k!=lo)std::fill(generation.begin(),generation.end(),0);
        U hash=0;for(int j=1;j<=k;++j)hash^=sig[j];
        for(int m=0;m<=limit;++m){
            std::size_t ix=hash&(capacity-1);
            while(generation[ix]==epoch && keys[ix]!=hash)ix=(ix+1)&(capacity-1);
            if(generation[ix]!=epoch){generation[ix]=epoch;keys[ix]=hash;first[ix]=m;}
            else if(std::uint64_t(first[ix])+k<=unsigned(m)){++matches;out<<"C "<<k<<" "<<first[ix]<<" "<<m<<"\n";}
            else ++near;
            if(m!=limit)hash^=sig[m+1]^sig[m+k+1];
        }
    }
    out<<"DONE "<<limit<<" "<<lo<<" "<<hi<<" "<<near<<" "<<matches<<"\n";
    std::cout<<"k "<<lo<<".."<<hi<<" n,m<= "<<limit<<" disjoint candidates "<<matches<<" time "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
