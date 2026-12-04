#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
#ifndef FERMAT_F
#define FERMAT_F U{1431699456}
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

constexpr U WHEEL=15015, PERIOD=2*WHEEL;
std::vector<std::vector<unsigned short>> make_wheel(){
  std::vector<std::vector<unsigned short>> wheel(WHEEL);
  const std::vector<unsigned> small={3,5,7,11,13};
  for(U u=0;u<WHEEL;++u){
    std::vector<U> ys={1}; U period=2;
    for(U l:small){
      U p=(F+u)%l;
      if(!p){ys.clear();break;}
      std::vector<bool> ok(l);
      for(U yr=0;yr<l;++yr){
        U q=(F+yr)%l;
        U v=(u%l*yr+l-(U)(G%l))%l;
        U num=(A%l*p*q+l-1%l)%l;
        ok[yr]=q && (v?(num+v)%l!=0:num==0);
      }
      std::vector<U> nxt;
      for(U y:ys)for(U j=0;j<l;++j){U z=y+period*j;if(ok[z%l])nxt.push_back(z);}
      ys.swap(nxt);period*=l;
    }
    std::sort(ys.begin(),ys.end());wheel[u].assign(ys.begin(),ys.end());
  }
  return wheel;
}
int main(int argc,char** argv) {
  if(argc!=2)return 2;
  std::ifstream src(argv[1]);if(!src)return 2;
  const auto wheel=make_wheel();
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
          if((p-1)%5==0||(p-1)%17==0||(p-1)%257==0||(p-1)%65539==0)continue;
          ++pcount;const W h=W(A)*p;const auto& ys=wheel[u%WHEEL];if(ys.empty())continue;
          for(auto s:intervals){
            ++prows;
            U y=U((G+s.lo+u-1)/u)|1,maxy=U((G+s.hi)/u);
            if(y<u+2)y=u+2;
            if(y>maxy)continue;
            U rem=y%PERIOD; auto it=std::lower_bound(ys.begin(),ys.end(),rem);
            size_t index=it-ys.begin(); U base=y-rem;
            if(index==ys.size()){index=0;base+=PERIOD;}
            y=base+ys[index];U q=F+y,v=U(W(u)*y-G);W num=h*q-1;
            for(;y<=maxy;){
              U curq=q,curv=v;W curnum=num;
              U jump;
              if(index+1==ys.size()){jump=PERIOD+ys[0]-ys[index];index=0;}
              else {jump=ys[index+1]-ys[index];++index;}
              y+=jump;q+=jump;v+=jump*u;num+=jump*h;
              ++checked;
              if(curnum%curv)continue;
              const W r=1+curnum/curv; if(r<=curq)continue;
              ++divisible;
              std::cout<<"HIT "<<s.id<<" "<<u<<" "<<curv<<" "<<p<<" "<<curq<<" "<<dec(r)<<"\n";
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
