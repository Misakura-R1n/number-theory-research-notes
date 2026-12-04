#include <algorithm>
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
          ++pcount;const W h=W(A)*p;
          for(auto s:intervals){
            ++prows;
            U y=U((G+s.lo+u-1)/u)|1,maxy=U((G+s.hi)/u);
            if(y<u+2)y=u+2;
            if(y>maxy)continue;
            U q=F+y,v=U(W(u)*y-G);W num=h*q-3;
            for(;y<=maxy;y+=2,q+=2,v+=2*u,num+=2*h){
              ++checked;
              if(num%v)continue;
              const W r=1+num/v; if(r<=q)continue;
              ++divisible;
              std::cout<<"HIT "<<s.id<<" "<<u<<" "<<v<<" "<<p<<" "<<q<<" "<<dec(r)<<"\n";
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
