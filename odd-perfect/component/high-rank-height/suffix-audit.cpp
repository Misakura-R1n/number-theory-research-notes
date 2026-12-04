#define main height_cli
#include "radical-totient.cpp"
#undef main
#include <sstream>
#include <random>
int main(){
    sieve(200000);
    std::array<U,6> known={3,5,17,257,117163,148727};
    std::ostringstream outbuf;auto actual=std::cout.rdbuf(outbuf.rdbuf());
    unsigned exact=0,synthetic=0;U syscalls=0;
    for(unsigned cut=0;cut<=3;++cut){
        W A=1,F=2,V=1;
        for(unsigned i=0;i<cut;++i){chosen[i]=known[i];A*=known[i];F*=known[i]-1;}
        for(unsigned i=cut;i<6;++i)V*=known[i];
        unsigned j=cut?std::upper_bound(primes.begin(),primes.end(),known[cut-1])-primes.begin():0;
        k=6;hits=0;test_suffix(cut,j,A,F,U(V),3);
        if(hits!=1||outbuf.str().find("3 5 17 257 117163 148727")==std::string::npos)std::abort();
        outbuf.str("");++exact;
    }
    std::mt19937 rng(20939062);
    for(unsigned trial=0;trial<2000;++trial){
        unsigned t=3+rng()%7;
        std::vector<unsigned> picks;
        while(picks.size()<t){U s=primes[rng()%35];if(std::find(picks.begin(),picks.end(),s)==picks.end())picks.push_back(s);}
        std::sort(picks.begin(),picks.end());
        W z=1,e=1;for(U p:picks){z*=p;e*=p-1;}
        if(z>1000000000000000ULL)continue;
        U V=U(z),E=U(e),g=std::gcd(V,E);
        if(g>31)continue;
        U m=E/g;
        auto bez=solve<U,std::int64_t>((V/g)%m,m,m,31);
        if(bez.g!=1)std::abort();
        W A=bez.inv+2*W(m),F=(A*V-g)/E;
        if(F&1){A+=m;F+=V/g;}
        if(V*A-F*E!=g||A%2!=1||F%2||F<=A)std::abort();
        k=t;hits=0;many(0,0,A,F,V,1u<<g);
        std::ostringstream want;want<<"SUPPORT "<<t<<" "<<g<<" "<<out(A*V);
        for(unsigned p:picks)want<<" "<<p;
        want<<"\n";
        if(outbuf.str().find(want.str())==std::string::npos)std::abort();
        syscalls+=hits;++synthetic;outbuf.str("");
    }
    std::cout.rdbuf(actual);
    std::cout<<"VALID actual_known_tails "<<exact<<" synthetic_exact_suffix_instances "<<synthetic<<" recovered_outputs "<<syscalls<<"\n";
    return 0;
}
