#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
struct Period { unsigned p; std::vector<U> bits; };
struct Tail {unsigned p, coeff, bias;};
int main(int argc,char** argv){
    if(argc!=5){std::cerr<<"affine r first_t count file\n";return 2;}
    const U r=std::stoull(argv[1]),first=std::stoull(argv[2]),count=std::stoull(argv[3]);
    const U a=360360*r, step=116396280;
    if(r>=323 || !count || first>std::numeric_limits<U>::max()-count) throw std::invalid_argument("bounds");
    constexpr int jset[]={1,2,3,4,5,6,8,9,10,12,18,20,24};
    std::array<bool,25> wanted{};
    for(int j:jset)wanted[j]=true;
    std::vector<bool> isprime(65522,true);
    std::vector<Period> dense,grouped;
    std::vector<Tail> tail;
    for(unsigned p=2;p<=65521;p++)if(isprime[p]){
        if(p<=65521/p)for(unsigned h=p*p;h<=65521;h+=p)isprime[h]=false;
        if(p<23)continue;
        unsigned coeff=step%p,bias=a%p;
        if(!coeff)throw std::logic_error("prime too small");
        if(p>541){tail.push_back({p,coeff,bias});continue;}
        std::vector<bool> good(p,true);
        for(unsigned i=0;i<p;++i){
            unsigned n=(bias+coeff*i)%p;
            for(int j:jset)if(n==static_cast<unsigned>(j)%p)good[i]=false;
        }
        Period e{p,std::vector<U>(p)};
        for(unsigned w=0;w<p;w++){
            U mask=0;
            for(unsigned b=0;b<64;b++)if(good[(first%p+64*w+b)%p])mask|=U(1)<<b;
            e.bits[w]=mask;
        }
        dense.push_back(std::move(e));
    }
    // Merge the first pairs to halve the memory passes. The lcm is their product.
    for(unsigned i=0;i<dense.size();){
        unsigned last=i+1,period=dense[i].p;
        while(last<dense.size() && period*dense[last].p<=220000 && last-i<3){
            period*=dense[last].p;last++;
        }
        Period g{period,std::vector<U>(period,~U(0))};
        for(unsigned k=i;k<last;k++){
            const auto& d=dense[k];
            for(unsigned w=0;w<period;w++)g.bits[w]&=d.bits[w%d.p];
        }
        grouped.push_back(std::move(g));i=last;
    }
    std::ofstream out(argv[4]);if(!out)throw std::runtime_error("opening output");
    const unsigned slab=2048;
    std::vector<U> words(slab);
    U ncoarse=0,kept=0;
    const auto t0=std::chrono::steady_clock::now();
    const U nw=(count+63)/64;
    for(U offset=0;offset<nw;offset+=slab){
        unsigned len=std::min<U>(slab,nw-offset);
        std::fill_n(words.begin(),len,~U(0));
        for(const auto& g:grouped){
            unsigned phase=offset%g.p;
            for(unsigned k=0;k<len;){
                unsigned take=std::min(len-k,g.p-phase);
                for(unsigned u=0;u<take;u++)words[k+u]&=g.bits[phase+u];
                k+=take;phase=0;
            }
        }
        for(unsigned i=0;i<len;i++)for(U word=words[i];word;word&=word-1){
            U off=64*(offset+i)+std::countr_zero(word);
            if(off>=count) continue;
            U t=first+off;ncoarse++;bool valid=true;
            for(const auto& q:tail){
                const unsigned rem=(q.bias+q.coeff*(t%q.p))%q.p;
                if(rem<25&&wanted[rem]){valid=false;break;}
            }
            if(valid){out<<t<<'\n';kept++;}
        }
    }
    std::cout<<r<<" "<<first<<" "<<count<<" "<<ncoarse<<" "<<kept<<" "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<"\n";
}
