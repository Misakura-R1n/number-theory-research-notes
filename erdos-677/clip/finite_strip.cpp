// Exhaust the finite part of the uniform slope obstruction. Equality of LCMs
// implies equality of these fingerprints, with no injectivity assumption.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <cstdlib>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;

static U weight(U x) {
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}

int main(int argc,char** argv) {
    const int cutoff=argc==3?atoi(argv[1]):1000000,ratio=argc==3?atoi(argv[2]):4500,slack=4096;
    if(cutoff<2||ratio<1||cutoff>100000000)return 3;
    const int end=cutoff+slack;
    vector<bool> prime(end+1,true),power(end+1,false);
    prime[0]=prime[1]=false;
    for(int p=2;p<=end;p++)if(prime[p]) {
        if(p<=end/p)for(int i=p*p;i<=end;i+=p)prime[i]=false;
        for(int64_t i=p;i<=end;i*=p)power[i]=true;
    }
    int high=end,maxlen=0;
    for(int m=end-1;m>=0;m--){if(prime[m+1])high=m+1;if(m<cutoff)maxlen=max(maxlen,high-m-1);}
    if(maxlen>=slack)return 2;
    vector<U> cells(end+1,0);
    for(int q=2;q<=end;q++)if(power[q])for(int i=q;i<=end;i+=q)cells[i]+=weight(q);
    long long starts=0;
    for(int k=1;k<=maxlen;k++) {
        if(power[k])for(int i=k;i<=end;i+=k)cells[i]-=weight(k);
        int limit=min(cutoff-1,ratio*k);
        vector<pair<U,int>> signatures;signatures.reserve(limit+1);
        U h=accumulate(cells.begin()+1,cells.begin()+k+1,U(0));
        for(int n=0;n<=limit;n++){signatures.emplace_back(h,n);h+=cells[n+k+1]-cells[n+1];}
        starts+=signatures.size();sort(signatures.begin(),signatures.end());
        for(size_t i=0,j=0;i<signatures.size();i=j){
            for(j=i+1;j<signatures.size() && signatures[j].first==signatures[i].first;j++);
            if(signatures[j-1].second-signatures[i].second>=k){
                cout<<"unresolved "<<k<<" "<<signatures[i].second<<" "<<signatures[j-1].second<<"\n";return 1;
            }
        }
    }
    cout<<"VERIFIED m<"<<cutoff<<" m<="<<ratio<<"k maximum prime-free length "<<maxlen<<" starts "<<starts<<" candidates 0\n";
}
