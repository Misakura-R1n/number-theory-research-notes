#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

#ifndef SUFFIX_THRESHOLD
#define SUFFIX_THRESHOLD 64
#endif
using U = std::uint64_t;
using W = __uint128_t;
constexpr unsigned rank_cap=24;
std::vector<unsigned> primes;
std::array<U,rank_cap> chosen{};
W X;
unsigned k;
std::array<U,rank_cap> nodes{}, loops{};
U leaf_visits, p_tested, divisions, integral, hits;
std::string out(W n){
    std::string s;do{s.push_back('0'+n%10);n/=10;}while(n);
    std::reverse(s.begin(),s.end());return s;
}
W asint(const char* s){
    W v=0;for(;*s;++s){if(*s<'0'||*s>'9')std::abort();v=10*v+(*s-'0');}return v;
}
U root(W x){
    U r=static_cast<U>(std::sqrt((long double)x));
    while(W(r)*r>x)--r;
    while(W(r+1)*(r+1)<=x)++r;
    return r;
}
// For all reported large final primes, verify using trial divisions up to sqrt(q).
bool prime(U q){
    if(q<2||!(q&1))return q==2;
    for(U i=3;i<=q/i;i+=2)if(q%i==0)return false;
    return true;
}
void sieve(unsigned n){
    std::vector<bool> a(n/2+1);
    for(U i=3;i*i<=n;i+=2)if(!a[i/2])for(U x=i*i;x<=n;x+=2*i)a[x/2]=true;
    for(unsigned i=3;i<=n;i+=2)if(!a[i/2])primes.push_back(i);
}
unsigned mask_after(unsigned mask,unsigned p,unsigned len){
    U d=p-1;
    for(unsigned i=0;i<len;++i){
        U s=chosen[i];if(s>d)break;
        if(d%s==0){
            if(s>=32)return 0;
            unsigned keep=0;
            for(unsigned e=s;e<32;e+=2*s)keep|=1u<<e;
            mask&=keep;if(!mask)return 0;
        }
    }
    return mask;
}

U product_prefixes,product_states;
struct EuclidResult{W g,inv;};
U skipped_lattice;
template<typename UInt,typename Int> EuclidResult solve(UInt A,UInt M,W cap,unsigned Dmax){
    UInt prev=M,cur=A;
    Int b=0,c=1;
    while(cur){
        UInt q=prev/cur,rem=prev%cur;
        Int n=b-static_cast<Int>(q)*c;
        if(cur>Dmax && W(n<0?-n:n)>cap){++skipped_lattice;return {0,0};}
        prev=cur;cur=rem;b=c;c=n;
    }
    if(b<0)b+=static_cast<Int>(M/prev);
    return {prev,static_cast<W>(b)};
}
void products(unsigned len,unsigned first,W A,W F,W d,W cap,unsigned mask){
    ++product_prefixes;
    const unsigned Dmax=31-__builtin_clz(mask);
    EuclidResult res=4*F<=INT64_MAX?
        solve<U,std::int64_t>(U(A),U(4*F),cap,Dmax):
        solve<W,__int128>(A,4*F,cap,Dmax);
    if(!res.g)return;
    W g=res.g,m=4*F/g,inv=res.inv;
    W base=A>=Dmax?1+2*A/d:1,lower=base*base;
    for(;mask;mask&=mask-1){
        unsigned delta=__builtin_ctz(mask);
        if(delta%g)continue;
        W z=((delta/g)*inv)%m;
        if(z<lower)z+=((lower-z+m-1)/m)*m;
        for(;z<=cap;z+=m){
            ++product_states;
            W v=d*z+delta;
            if(v%F)std::abort();
            W sum=1+v/F,ss=sum*sum,four=4*z;
            if(ss<=four)continue;
            W square=ss-four;unsigned m64=U(square)&63;
            if(!(0x0202021202030213ULL&(1ULL<<m64)))continue;
            U dif=root(square);if(W(dif)*dif!=square || ((sum-dif)&1))continue;
            W p=(sum-dif)/2,q=(sum+dif)/2;
            if(p<primes[first] || p>=q || q>UINT64_MAX)continue;
            if(!prime(U(p))||!prime(U(q)))continue;
            if(A*z-F*(p-1)*(q-1)!=delta)std::abort();
            ++hits;std::cout<<"SUPPORT "<<k<<" "<<delta<<" "<<out(A*z);
            for(unsigned i=0;i<len;++i)std::cout<<" "<<chosen[i];
            std::cout<<" "<<U(p)<<" "<<U(q)<<"\n";
        }
    }
}

U many_prefixes,many_residues,many_factor_trials,many_full_factors;
U maxfactor(U n,unsigned t){
    U u=static_cast<U>(std::pow(static_cast<long double>(n),1.0L/t));
    auto within=[&](U v){W a=1;for(unsigned i=0;i<t;++i){a*=v;if(a>n)return false;}return true;};
    while(!within(u))--u;
    while(within(u+1))++u;
    return u;
}
void test_suffix(unsigned len,unsigned first,W A,W F,U V,unsigned delta){
    const unsigned t0=k-len;
    U n=V,last=primes[first]-1;unsigned t=t0,j=first;
    W want=(A*V-delta)/F;
    if(V<3||V%2==0)return;
    if(last>=47 && !(V%3 && V%5 && V%7 && V%11 && V%13 && V%17 && V%19 && V%23 && V%29 && V%31 && V%37 && V%41 && V%43 && V%47))return;
    if(last>=97 && !(V%53 && V%59 && V%61 && V%67 && V%71 && V%73 && V%79 && V%83 && V%89 && V%97))return;
    while(t>2){
        U hi=maxfactor(n,t);bool removed=false;
        for(;j<primes.size()&&primes[j]<=hi;++j){
            U p=primes[j];++many_factor_trials;
            if(n%p)continue;
            n/=p;if(n%p==0 || want%(p-1))return;
            want/=(p-1);
            chosen[k-t]=last=p;--t;++j;removed=true;break;
        }
        if(!removed || (want&((W(1)<<t)-1)))return;
    }
    ++many_full_factors;
    if(want>=n)return;
    W sum=W(n)+1-want;
    if(sum>n)return;
    W sq=sum*sum;
    if(sq<=4*W(n))return;
    sq-=4*W(n);
    if(!(0x0202021202030213ULL&(1ULL<<(U(sq)&63))))return;
    U diff=root(sq);
    if(W(diff)*diff!=sq || ((sum-diff)&1))return;
    U p=U((sum-diff)/2),q=U((sum+diff)/2);
    if(p<=last || p>=q || !prime(p) || !prime(q))return;
    chosen[k-2]=p;n=q;
    ++hits;std::cout<<"SUPPORT "<<k<<" "<<delta<<" "<<out(A*V);
    for(unsigned i=0;i<k-1;++i)std::cout<<" "<<chosen[i];
    std::cout<<" "<<n<<"\n";
}
void many(unsigned len,unsigned j,W A,W F,W cap,unsigned mask){
    ++many_prefixes;const unsigned t=k-len,Dmax=31-__builtin_clz(mask);
    W mod=F<<t;
    EuclidResult res=mod<=INT64_MAX?
        solve<U,std::int64_t>(U(A),U(mod),cap,Dmax):solve<W,__int128>(A,mod,cap,Dmax);
    if(!res.g)return;
    W m=mod/res.g;
    for(;mask;mask&=mask-1){
        unsigned D=__builtin_ctz(mask);if(D%res.g)continue;
        W first=((D/res.g)*res.inv)%m;
        for(W z=first;z<=cap;z+=m){
            ++many_residues;
            if(z==0 || A*z<D || (A*z-D)%F)continue;
            test_suffix(len,j,A,F,U(z),D);
        }
    }
}
void walk(unsigned len,unsigned first,W A,W F,unsigned mask){
    ++nodes[len];
    const unsigned t=k-len;
    const W d=F-A, cap=X/A;
    unsigned near=first;
    if(len && A>=static_cast<unsigned>(31-__builtin_clz(mask))){
        W y=1+(t*A)/d;
        if(y>cap)return;
        W cutoff=cap/y, pow=1;
        for(unsigned i=0;i<t;++i){
            if(pow>cutoff)return;
            pow*=y;
        }
    }
    if(len){
        W lo=F/d+1;
        if(lo>primes.back())return;
        near=std::lower_bound(primes.begin()+first,primes.end(),static_cast<unsigned>(lo))-primes.begin();
    }
    if(t>2 && len && cap<=UINT64_MAX && near<primes.size()){
        const unsigned top=31-__builtin_clz(mask);
        if(cap*top<SUFFIX_THRESHOLD*(F<<t)){many(len,near,A,F,cap,mask);return;}
    }
    if(t==2){
        ++leaf_visits;
        const U maxp=root(cap);
        W lim=(2*F-1)/d;
        U hi=lim<maxp?(U)lim:maxp;
        if(near>=primes.size() || primes[near]>hi)return;
        const unsigned Dmax=31-__builtin_clz(mask);
        auto fits=[&](U p){return W(p)*(F*(p-1)-Dmax)<=cap*(d*p-F);};
        if(!fits(hi))return;
        if(!fits(primes[near])){
            auto j=std::lower_bound(primes.begin()+near,primes.end(),hi);
            auto pos=std::partition_point(primes.begin()+near,j,[&](unsigned p){return !fits(p);});
            near=unsigned(pos-primes.begin());
        }
        if(cap<=UINT64_MAX && near<primes.size() && primes[near]<hi && hi-primes[near]>500){
            W range=hi-primes[near], gmax=Dmax;
            if((cap/F+1)*gmax*__builtin_popcount(mask)*40<range){
                products(len,near,A,F,d,cap,mask);return;
            }
        }
        for(unsigned j=near;j<primes.size()&&primes[j]<=hi;++j){
            U p=primes[j];
            if(A*p*p<=F*(p-1)*(p-1))break;
            ++p_tested;
            W h=d*p-F, B=F*(p-1);
            W rem=B<=UINT64_MAX?W(U(B)%U(h)):B%h;
            if(rem>Dmax)continue;
            for(W v=rem;v<=Dmax;v+=h){
                unsigned delta=unsigned(v);
                if(!(mask&(1u<<delta)))continue;
                ++divisions;
                W q=(B-delta)/h;
                if(q<=p || q>cap/p)continue;
                ++integral;
                if(q>UINT64_MAX)std::abort();
                if(!prime(U(q)))continue;
                ++hits;
                std::cout<<"SUPPORT "<<k<<" "<<delta<<" "<<out(A*p*q);
                for(unsigned i=0;i<len;++i)std::cout<<" "<<chosen[i];
                std::cout<<" "<<p<<" "<<U(q)<<"\n";
            }
        }
        return;
    }
    for(unsigned j=near;j+t<=primes.size();++j){
        unsigned p=primes[j]; W prod=1,phi=1;
        // Consecutive primes give the smallest possible product and the largest
        // possible Euler abundance among completions beginning at p.
        for(unsigned i=0;i<t;++i){
            U s=primes[j+i];
            prod*=s;
            if(prod>cap)return;
            phi*=s-1;
        }
        if(A*prod<=F*phi)return;
        ++loops[len];
        unsigned good=mask_after(mask,p,len);
        if(len==0){
            unsigned lim=(k+p-2)/2; if(lim>=32)std::abort();
            good=0;for(unsigned e=1;e<=lim;e+=2)if(p!=3||e%3!=1)good|=1u<<e;
        }
        if(!good)continue;
        chosen[len]=p;
        W newF=F*(p-1),newA=A*p;
        if(newF<=newA)continue;
        walk(len+1,j+1,newA,newF,good);
    }
}
int main(int argc,char** argv){
    if(argc<3||argc>4)return 2;
    X=asint(argv[1]);unsigned kmin=std::atoi(argv[2]),kmax=argc==4?std::atoi(argv[3]):rank_cap-1;
    if(kmin<3||kmax>=rank_cap||kmin>kmax||X>asint("10000000000000000000000000000"))return 2;
    U small[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
    W init=1;for(unsigned i=0;i<kmin-2;++i)init*=small[i];
    // If p is the penultimate prime then p<2F/(F-A)<=2A+2.
    // Since X>=A*p*q>A*p^2, we get (p-2)^3<2X.
    U cubic=static_cast<U>(std::cbrt((long double)(2*X)));
    while(W(cubic)*cubic*cubic>2*X)--cubic;
    while(W(cubic+1)*(cubic+1)*(cubic+1)<=2*X)++cubic;
    U bound=std::min(root(X/init),cubic+2);if(bound>800000000)return 3;
    sieve(std::max<U>(1000,bound+2000));
    if(primes.back()<=bound)std::abort();
    std::cout<<"BEGIN "<<out(X)<<" "<<kmin<<" "<<bound<<"\n"<<std::flush;
    W primorial=1;
    for(k=1;k<=kmax;++k){
        primorial*=small[k-1];if(primorial>X)break;if(k<kmin)continue;
        many_prefixes=many_residues=many_factor_trials=many_full_factors=skipped_lattice=product_prefixes=product_states=leaf_visits=p_tested=divisions=integral=hits=0;nodes.fill(0);loops.fill(0);
        auto start=std::chrono::steady_clock::now();
        walk(0,0,1,2,~0u);
        std::cout<<"RANK "<<k<<" prefixes "<<std::accumulate(nodes.begin(),nodes.end(),U(0))<<" leaf "<<leaf_visits<<" p_tests "<<p_tested<<" product_prefixes "<<product_prefixes<<" suffix_calls "<<many_prefixes<<" suffix_residues "<<many_residues<<" suffix_factortests "<<many_factor_trials<<" suffix_completed "<<many_full_factors<<" product_states "<<product_states<<" lattice_excluded "<<skipped_lattice<<" D_tests "<<divisions<<" integral "<<integral<<" supports "<<hits<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n"<<std::flush;
    }
    std::cout<<"COMPLETE "<<out(X)<<"\n";return 0;
}
