// Verify a consecutive covering chain of primes by exact trial division.
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <iostream>
using namespace std;
using U=uint64_t;
int main(int argc,char** argv){
    if(argc!=4)return 2;
    U first=strtoull(argv[1],nullptr,10),last=strtoull(argv[2],nullptr,10),ratio=strtoull(argv[3],nullptr,10);
    if(first<10||first>last||ratio==0||ratio>=first/2||last>20000000000ULL)return 3;
    vector<unsigned> small;
    for(unsigned i=2;U(i)*i<=2*last;i++){
        bool ok=true;for(auto p:small){if(p*p>i)break;if(i%p==0){ok=false;break;}}
        if(ok)small.push_back(i);
    }
    auto prime=[&](U n){for(unsigned p:small){if(U(p)*p>n)return true;if(n%p==0)return false;}return true;};
    U cur=first-(first%2==0);while(!prime(cur))cur-=2;
    U begin=cur,count=0;
    while(cur<=last){U next=cur+cur/ratio;next-=(next%2==0);
        while(next>cur && !prime(next))next-=2;
        if(next<=cur){cerr<<"uncovered "<<cur<<"\n";return 1;}
        cur=next;count++;
    }
    cout<<"VERIFIED prime ladder "<<begin<<".."<<cur<<" ratio "<<ratio<<" hops "<<count<<"\n";
}
