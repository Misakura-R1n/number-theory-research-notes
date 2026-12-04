#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
std::string dec(W x){
    std::string out;
    do {out.push_back(char('0'+x%10));x/=10;} while(x);
    std::reverse(out.begin(),out.end());return out;
}
W gcdw(W a,W b){while(b){W r=a%b;a=b;b=r;}return a;}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    const U limit=std::stoull(argv[1]);
    const std::string prefix=argv[2];
    std::ifstream seeds("mixed-three-bases.txt"),known("mixed-three-prefix-detect.txt");
    std::ofstream hard(prefix+"-hard.txt"),hits(prefix+"-hits.txt");
    std::map<std::pair<U,U>,U> established;
    U lowpart,highpart,largest;
    while(known>>highpart>>lowpart>>largest)established[{highpart,lowpart}]=largest;
    const U size=300000;std::vector<bool> sieve(size+1,true);
    std::vector<U> primes;
    for(U p=2;p<=size;++p)if(sieve[p]){
        if(p>2)primes.push_back(p);
        if(p*p<=size)for(U v=p*p;v<=size;v+=p)sieve[v]=false;
    }
    U rows=0,stems=0,hardrows=0,trials=0,solutions=0,rank;
    W rawHardWidth=0; 
    while(seeds>>rank){
        std::vector<U> S(rank);W A=1,B=2;
        for(auto &p:S){seeds>>p;A*=p;B*=p-1;}
        W g=B-A;assert(A<B);++rows;
        U k=rank+3;
        W h1=(3*B-1)/g;assert(h1<size);
        for(auto it=std::lower_bound(primes.begin(),primes.end(),(U)(B/g+1));it!=primes.end()&&*it<=h1;++it){
            U p=*it;
            if(std::binary_search(S.begin(),S.end(),p))continue;
            W M=A*p,F=B*(p-1),c=F-M;
            U smallest=std::min(p,S.front()),dmax=(k+smallest-2)/2;
            W h=gcdw(M,F);if(h>dmax || !(h%2))continue;
            W end=(2*F-1)/c;
            auto listed=established.find({static_cast<U>(M>>64),static_cast<U>(M)});
            if(listed!=established.end())end=std::min<W>(end,listed->second-1);
            W start=std::max<W>(p+1,F/c+1);if(end<start)continue;++stems;
            if(end-start+1>limit || end>size){
                hard<<rank;
                for(auto s:S)hard<<' '<<s;
                hard<<' '<<p<<' '<<dec(start)<<' '<<dec(end)<<'\n';
                ++hardrows;rawHardWidth+=end-start+1;continue;
            }
            for(auto jt=std::lower_bound(primes.begin(),primes.end(),(U)start);jt!=primes.end()&&*jt<=end;++jt){
                U q=*jt;if(std::binary_search(S.begin(),S.end(),q))continue;
                ++trials;
                W newF=F*(q-1),gap=c*q-F;
                for(W D=newF%gap;D<=dmax;D+=gap){
                    if(!(D%2))continue;
                    W r=(newF-D)/gap;
                    if(r<=q || (r<=S.back() && std::binary_search(S.begin(),S.end(),(U)r)))continue;
                    assert(gap*r==newF-D);
                    hits<<rank;for(auto s:S)hits<<' '<<s;
                    hits<<' '<<p<<' '<<q<<' '<<dec(r)<<' '<<dec(D)<<'\n';++solutions;
                }
            }
        }
    }
    std::cout<<"rows="<<rows<<" stems="<<stems<<" deferred="<<hardrows<<" deferred_span="<<dec(rawHardWidth)
             <<" tests="<<trials<<" integer_hits="<<solutions<<'\n';
}

