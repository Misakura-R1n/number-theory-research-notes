#include <algorithm>
#include <numeric>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
#ifndef FERMAT_F
#define FERMAT_F (U{1} << 32)
#endif
constexpr U F = FERMAT_F;
constexpr U A = F - 1;
constexpr W G = static_cast<W>(F) * A;
struct Box { unsigned id; U lo; U hi; };
std::string dec(W n) {
  std::string s;
  do {s.push_back(char('0' + n%10)); n/=10;} while(n);
  std::reverse(s.begin(),s.end()); return s;
}

struct Uint192 { W hi; U lo; };
Uint192 terminal(U p,U u) {
  const W z=W(p)*(p-1);
  W lower=W(U(z))*U(G),high=(z>>64)*U(G)+(lower>>64);
  U lo=U(lower),sub=3*u;
  if(lo<sub)--high;
  return {high,lo-sub};
}
W by64(Uint192 t,U d){
  W hi=t.hi/d, rem=t.hi%d;
  return (hi<<64)+((rem<<64)+t.lo)/d;
}
bool square_le(U z,Uint192 t){
  W a=W(z)*z;
  return (a>>64)<t.hi || ((a>>64)==t.hi && U(a)<=t.lo);
}
U mod_inverse(U a,U m){
  if(m==1)return 0;
  std::int64_t x=1,y=0;U b=m;
  while(b){U q=a/b,temp=a%b;a=b;b=temp;auto v=x-std::int64_t(q)*y;x=y;y=v;}
  if(a!=1)std::abort();return x<0?U(x+std::int64_t(m)):U(x);
}
int main(int argc,char** argv) {
  if(argc!=2)return 2;
  std::ifstream src(argv[1]);if(!src)return 2;
  std::vector<unsigned> primes;
  for(unsigned q=3;q<=100000;q+=2) {
    bool ok=true;
    for(auto p:primes){if(U(p)*p>q)break;if(q%p==0){ok=false;break;}}
    if(ok)primes.push_back(q);
  }
  U a,b,segments=0,pcount=0,prows=0,checked=0,divisible=0;
  unsigned k;
  bool sq256[256]={},sq15015[15015]={}; for(U j=0;j<15015;++j){sq15015[j*j%15015]=true;sq256[j*j%256]=true;}
  while(src>>a>>b>>k) {
    std::vector<Box> intervals(k);for(auto& s:intervals) if(!(src>>s.id>>s.lo>>s.hi))return 3;
    ++segments;
    for(U lo=a;lo<=b;) {
      const U hi=std::min(b,lo+1048575), first=(F+lo)|1,last=F+hi;
      if(first<=last){
        std::vector<unsigned char> possible((last-first)/2+1,1);
        for(U p:primes) {
          if(p*p>last)break;
          U j=(first+p-1)/p*p;if(!(j&1))j+=p;
          for(;j<=last;j+=2*p)possible[(j-first)/2]=0;
        }
        for(size_t j=0;j<possible.size();++j)if(possible[j]) {
          const U p=first+2*j,u=p-F;
          if((p-1)%5==0||(p-1)%17==0||(p-1)%257==0||(p-1)%65537==0)continue;
          ++pcount;const W B=W(F)*(p-1);const auto N=terminal(p,u);
          U gd=std::gcd(u,U(G));if(3%gd)continue;
          U step=u/gd,inv=mod_inverse(U((B/gd)%step),step);
          U pos=(1+(3/gd)*inv)%step;
          if(pos&1)pos+=step; step*=2;
          const W twosqrt=W(2)*F*p-F-p-1;
          for(auto s:intervals){
            ++prows;
            if(!square_le(s.lo,N))continue;
            W hi=(2*B+s.lo+by64(N,s.lo))/u;
            W lo=(2*B+(square_le(s.hi,N)?(s.hi+by64(N,s.hi)):twosqrt))/u;
            if(hi>UINT64_MAX || lo>hi)std::abort();
            U tlo=U(lo),thi=U(hi);
            U t=tlo+(pos+step-tlo%step)%step;
            if(t>thi)continue;
            W pp=(B*(t-1)-3)/u; const W pinc=2*B/gd;
            for(;t<=thi;t+=step,pp+=pinc){
              ++checked;const W tt=W(t)*t;
              if(tt<4*pp)continue;
              const W d=tt-4*pp;
              if(!sq256[U(d)&255]||!sq15015[U(d%15015)])continue;
              U z=U(std::sqrt((long double)d));
              while(W(z)*z>d)--z;
              while(W(z+1)*(z+1)<=d)++z;
              if(W(z)*z!=d || !z || z>t || ((t-z)&1))continue;
              U q=(t-z)/2,r=(t+z)/2;
              if(q<=p || !((q&r)&1))continue;
              W prod=W(u)*(q-F);if(prod<G+s.lo || prod>G+s.hi)continue;
              ++divisible;
              std::cout<<"HIT "<<s.id<<" "<<u<<" "<<U(prod-G)<<" "<<p<<" "<<q<<" "<<r<<"\n";
            }
          }
        }
      }
      lo=hi+1;
    }
  }
  std::cout<<"DONE segments="<<segments<<" prime_u="<<pcount<<" prime_rows="<<prows<<" y_checked="<<checked<<" integral="<<divisible<<"\n";
  return src.eof()?0:4;
}
