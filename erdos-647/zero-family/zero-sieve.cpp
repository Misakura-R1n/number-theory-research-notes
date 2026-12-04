#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint64_t;
struct SievePrime { unsigned p, coeff; std::vector<U> period; };
int main(int argc,char** argv) {
    if(argc!=7){std::cerr<<"Usage: zero-sieve B first_t count last_shift max_prime output\n";return 2;}
    const U B=std::stoull(argv[1]),first=std::stoull(argv[2]),count=std::stoull(argv[3]);
    const int last=std::stoi(argv[4]),maxprime=std::stoi(argv[5]);
    const int dense_limit=541;
    std::vector<int> shifts;
    std::vector<unsigned char> wanted(25),prime(maxprime+1,true);
    for(int j:{1,2,3,4,5,6,8,9,10,12,16,18,20,24}) if(j<=last) {
        if(B%j || ((B/j)%4 && (B/j)%3 && (B/j)%7)) throw std::invalid_argument("linear form needs a nonsquare residue");
        if(first==0 || static_cast<__uint128_t>(B/j)*first<=static_cast<unsigned>(maxprime+1)) throw std::invalid_argument("linear forms must exceed sieve primes"); shifts.push_back(j);wanted[j]=true;
    }
    if(first+count<first) throw std::overflow_error("t overflow");
    std::vector<SievePrime> dense,tail;
    for(int p=2;p<=maxprime;p++) if(prime[p]) {
        if(p<=maxprime/p) for(int i=p*p;i<=maxprime;i+=p) prime[i]=false;
        if(B%p==0){
            for(int j:shifts) if((B/j)%p!=0) throw std::invalid_argument("some B/j missing a prime of B");
            continue;
        }
        const unsigned c=B%p;
        SievePrime e{static_cast<unsigned>(p),c,{}};
        if(p>dense_limit){tail.push_back(e);continue;}
        std::vector<char> good(p,true);
        for(int t=0;t<p;t++) for(int j:shifts) if((c*t)%p==static_cast<unsigned>(j%p)) good[t]=false;
        e.period.resize(p);
        for(unsigned w=0;w<e.p;w++){
            U mask=0;
            for(unsigned bit=0;bit<64;bit++) if(good[(first%p+64*w+bit)%p]) mask|=U(1)<<bit;
            e.period[w]=mask;
        }
        dense.push_back(std::move(e));
    }
    std::ofstream output(argv[6]);if(!output) throw std::runtime_error("failed to open output");
    const unsigned block=1024;
    std::vector<U> masks(block);
    U candidate_count=0,full_count=0;
    const auto start=std::chrono::steady_clock::now();
    for(U w=0;w<(count+63)/64;w+=block){
        unsigned length=std::min<U>(block,(count+63)/64-w);
        std::fill_n(masks.begin(),length,~U(0));
        for(const auto& e:dense) {
            unsigned phase=w%e.p;
            for(unsigned i=0;i<length;){
                unsigned len=std::min(length-i,e.p-phase);
                for(unsigned j=0;j<len;j++) masks[i+j]&=e.period[phase+j];
                i+=len;phase=0;
            }
        }
        for(unsigned i=0;i<length;i++){
            U mask=masks[i];
            while(mask){
                unsigned bit=std::countr_zero(mask);mask&=mask-1;
                U d=(w+i)*64+bit;if(d>=count)continue;
                U t=first+d;candidate_count++;bool valid=true;
                for(const auto& e:tail) {
                    U r=(e.coeff*(t%e.p))%e.p;
                    if(r<wanted.size() && wanted[r]){valid=false;break;}
                }
                if(valid){output<<t<<'\n';full_count++;}
            }
        }
    }
    double time=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout<<"B="<<B<<" first="<<first<<" count="<<count<<" jmax="<<last<<" prime_limit="<<maxprime
             <<" dense_survivors="<<candidate_count<<" survivors="<<full_count<<" sec="<<time<<std::endl;
}
