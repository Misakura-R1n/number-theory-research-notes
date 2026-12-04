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
struct Tail {unsigned p, coeff, bias; U inv;};
unsigned reduce64(U number,unsigned p,U inv) {
    unsigned r=number-U((__uint128_t(number)*inv)>>64)*p;
    return r>=p?r-p:r;
}
int main(int argc,char** argv){
    if(argc<6){std::cerr<<"affine r first_t count file\n";return 2;}
    const U r=std::stoull(argv[1]),first=std::stoull(argv[2]),count=std::stoull(argv[3]);
    const U a=360360*r, step=116396280;
    if(r>=323 || !count || first>std::numeric_limits<U>::max()-count) throw std::invalid_argument("bounds");
    std::vector<int> jset;
    for(int k=5;k<argc;k++)jset.push_back(std::stoi(argv[k]));
    const unsigned maxj=*std::max_element(jset.begin(),jset.end());
    if(maxj>=541)throw std::invalid_argument("tail assumes shifts below 541");
    std::vector<unsigned char> wanted(maxj+1);
    for(int j:jset)wanted[j]=true;
    std::vector<bool> isprime(65522,true);
    std::vector<Period> dense,grouped;
    std::vector<Tail> tail;
    for(unsigned p=2;p<=65521;p++)if(isprime[p]){
        if(p<=65521/p)for(unsigned h=p*p;h<=65521;h+=p)isprime[h]=false;
        if(p<23)continue;
        unsigned coeff=step%p,bias=a%p;
        if(!coeff)throw std::logic_error("prime too small");
        if(p>541){tail.push_back({p,coeff,bias,std::numeric_limits<U>::max()/p});continue;}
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
    constexpr unsigned slab=1024;
    constexpr unsigned nstream=6;
    std::vector<unsigned> phases(grouped.size());
    std::vector<U> words(slab);
    U ncoarse=0,kept=0;
    const auto t0=std::chrono::steady_clock::now();
    const U nw=(count+63)/64;
    for(U offset=0;offset<nw;offset+=slab){
        unsigned len=std::min<U>(slab,nw-offset);
        std::fill_n(words.begin(),len,~U(0));
        for(unsigned gi=0;gi<grouped.size();gi++){
            const auto& g=grouped[gi]; unsigned phase=offset%g.p;
            if(gi>=nstream){phases[gi]=phase;continue;}
            for(unsigned k=0;k<len;){
                unsigned take=std::min(len-k,g.p-phase);
                for(unsigned u=0;u<take;u++)words[k+u]&=g.bits[phase+u];
                k+=take;phase=0;
            }
        }
        for(unsigned i=0;i<len;i++){
            U alive=words[i];
            for(unsigned k=nstream;k<grouped.size()&&alive;k++){
                const auto& g=grouped[k];unsigned x=i+phases[k];
                if(x>=g.p)x%=g.p;
                alive&=g.bits[x];
            }
            for(U word=alive;word;word&=word-1){
            U off=64*(offset+i)+std::countr_zero(word);
            if(off>=count) continue;
            U t=first+off;ncoarse++;bool valid=true;
            for(const auto& q:tail){
                const unsigned tx=reduce64(t,q.p,q.inv);
                const unsigned rem=reduce64(U(q.bias)+U(q.coeff)*tx,q.p,q.inv);
                if(rem<=maxj&&wanted[rem]){valid=false;break;}
            }
            if(valid){out<<t<<'\n';kept++;}
            }
        }
    }
    std::cout<<r<<" "<<first<<" "<<count<<" "<<ncoarse<<" "<<kept<<" "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<"\n";
}
