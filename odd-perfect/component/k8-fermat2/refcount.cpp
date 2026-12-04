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

  U a,b;unsigned id;std::vector<U> totals(25),eligible(25);
  while(src>>id>>a>>b) {
    for(U lo=a;lo<=b;) {
      U hi=std::min(b,lo+1048575),first=(F+lo)|1,last=F+hi;
      if(first<=last) {
        std::vector<unsigned char> bits((last-first)/2+1,1);
        for(U p:primes){if(p*p>last)break;U j=(first+p-1)/p*p;if(!(j&1))j+=p;for(;j<=last;j+=2*p)bits[(j-first)/2]=0;}
        for(U j=0;j<bits.size();++j) if(bits[j]){U p=first+2*j;
          ++totals[id];if((p-1)%5&&(p-1)%17&&(p-1)%257&&(p-1)%65537)++eligible[id];
        }
      }
      lo=hi+1;
    }
  }
  for(unsigned i=0;i<totals.size();++i)std::cout<<i<<" "<<totals[i]<<" "<<eligible[i]<<"\n";
}
