#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using U=uint64_t;
using W=__uint128_t;
using I=__int128_t;
struct Span{U low,high;};
struct Piece{U low,high,xlow,xhigh,slow,shigh; bool trace;};
struct Counts{U bins=0,primes=0,leaves=0,deferred=0,direct=0,trace=0,hits=0;};
U ceildiv(U n,U d){return n/d+(n%d!=0);}
U floorroot(W n){
    U r=static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while((W)r*r>n)--r;
    while((W)(r+1)*(r+1)<=n)++r;
    return r;
}
U invmod(U a,U m){
    U r=m,s=a%m; I u=0,v=1;
    while(s){U t=r/s; U rem=r%s; I w=u-(I)t*v; r=s;s=rem;u=v;v=w;}
    assert(r==1);u%=m; return u<0?u+m:u;
}
std::string decimal(W x){
    std::string out;
    do{out.push_back('0'+x%10);x/=10;}while(x);
    std::reverse(out.begin(),out.end());return out;
}

int main(int argc,char**argv){
    if(argc!=4)return 2;
    std::ifstream input(argv[1]);U cap=std::stoull(argv[2]);
    std::string label=argv[3];
    std::ofstream deferred(label+"-deferred.txt"),hits(label+"-hits.txt");
    U p4,p5,count;input>>p4>>p5>>count;
    U R=255*p4*p5,F=256*(p4-1)*(p5-1),g=F-R;
    assert(input && hits && deferred && g>0 && 3%std::gcd(R,F)==0);
    U prime_limit=floorroot(3*(W)F/g)+1;
    std::vector<bool> composite(prime_limit+1);
    std::vector<U> small;
    for(U i=2;i<=prime_limit;++i)if(!composite[i]){
        small.push_back(i);for(U j=i*i;j<=prime_limit;j+=i)composite[j]=true;
    }
    std::array<bool,64> sq64{};std::array<bool,63> sq63{};
    for(U j=0;j<64;++j){sq64[j*j%64]=true;sq63[j*j%63]=true;}
    Counts stats;
    const U block=65536;
    for(U k=0;k<count;++k){
        U a,b,length;input>>a>>b>>length;
        std::vector<Span> spans(length);
        for(auto& it:spans)input>>it.low>>it.high;
        assert(input&&a<=b);
        if(spans.empty())continue;
        ++stats.bins;
        U lo=std::max(p5+1,ceildiv(F+a,g)),hi=(F+b)/g;
        for(U first=lo;first<=hi;first+=block){
            U last=std::min(hi,first+block-1);
            std::vector<bool> sieve(last-first+1);
            for(U l:small){
                if(l*l>last)break;
                for(U n=std::max(l*l,ceildiv(first,l)*l);n<=last;n+=l)sieve[n-first]=true;
            }
            for(U p=first;p<=last;++p)if(!sieve[p-first]){
                if((p-1)%5==0||(p-1)%17==0||(p-1)%p4==0||(p-1)%p5==0)continue;
                ++stats.primes;
                U h=(F%3==0 || (p-1)%3==0)?3:1,d=3/h;
                W Bbig=(W)F*(p-1)/h,Mbig=(W)R*p/h;
                assert(Bbig<(W(1)<<63) && Mbig<Bbig);
                U B=Bbig,M=Mbig,c=B-M;
                assert(c<=UINT64_MAX/4);
                W N=(W)B*M-c*d;
                U end=floorroot(N-1);
                std::vector<Piece> work;W cost=0;
                for(Span z:spans){
                    U xlo=ceildiv(z.low,h),xhi=std::min(end,z.high/h);
                    if(xlo>xhi)continue;
                    U qlo=std::max<U>(p+1,((W)B+xlo+c-1)/c);
                    qlo+=!(qlo&1);
                    U qhi=((W)B+xhi)/c;
                    if(qlo>qhi)continue;
                    xlo=(W)c*qlo-B;
                    xhi=(W)c*qhi-B;
                    W sl=((W)2*B+xhi+N/xhi)/c;
                    W sh=((W)2*B+xlo+N/xlo)/c;
                    U nd=(qhi-qlo)/2+1;
                    W nt=(sh-sl)/(4*c)+1;
                    bool trace=nt<nd && sh<(W(1)<<60);
                    cost+=trace?nt:nd;
                    if(cost>cap)break;
                    work.push_back({qlo,qhi,xlo,xhi,(U)sl,(U)sh,trace});
                }
                if(cost>cap){
                    ++stats.deferred;
                    deferred<<p4<<' '<<p5<<' '<<p<<' '<<B<<' '<<M<<' '<<decimal(cost)<<'\n';
                    continue;
                }
                if(work.empty())continue;
                ++stats.leaves;
                auto report=[&](U q,W r){
                    assert(q>p && r>q);
                    assert(((W)B*(q-1)-d)/((W)c*q-B)==r && ((W)B*(q-1)-d)%((W)c*q-B)==0);
                    hits<<p4<<' '<<p5<<' '<<p<<' '<<q<<' '<<decimal(r)<<'\n';++stats.hits;
                };
                U mod=4*c, residue=0;bool prepared=false;
                for(auto &z:work){
                    if(!z.trace){
                        for(U q=z.low;q<=z.high;q+=2){
                            if(q%3==0||q%5==0||q%7==0||q%11==0||q%13==0)continue;
                            ++stats.direct;W x=(W)c*q-B,num=(W)B*(q-1)-d;
                            if(num%x==0){W r=num/x;if(r>q && (r&1))report(q,r);}
                        }
                        continue;
                    }
                    if(!prepared){residue=(1+d*invmod(M,mod))%mod;prepared=true;}
                    U s=z.slow+(residue+mod-z.slow%mod)%mod;
                    if(s>z.shigh)continue;
                    W product=((W)B*(s-1)-d)/c;
                    for(;s<=z.shigh;s+=mod,product+=4*(W)B){
                        ++stats.trace;U t=s/2;W square=(W)t*t;
                        if(square<=product)continue;
                        W disc=square-product;
                        if(!sq64[(U)disc%64]||!sq63[disc%63])continue;
                        U w=floorroot(disc);
                        if((W)w*w!=disc)continue;
                        U q=t-w,r=t+w;
                        if(q<z.low||q>z.high||!(q&1)||!(r&1))continue;
                        report(q,r);
                    }
                }
            }
        }
    }
    std::cout<<"bins="<<stats.bins<<" primes="<<stats.primes<<" leaves="<<stats.leaves<<" deferred="<<stats.deferred<<" direct="<<stats.direct<<" trace="<<stats.trace<<" hits="<<stats.hits<<'\n';
}

