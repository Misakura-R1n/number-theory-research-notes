#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <set>
#include <vector>
using U=std::uint64_t;
int choose2(int n){return n*(n-1)/2;}
int choose3(int n){return n*(n-1)*(n-2)/6;}
struct Ferrers {
    int a,b,c,h,budget,threshold;
    std::vector<int> alpha,beta,gamma,delta,eta,theta,ranks;
    std::vector<std::array<int,3>> triples;
    std::set<U> signatures;
    long long oriented=0,minimum_ok=0;
    std::ofstream output;
    Ferrers(int x,int y,int z,const char*file):a(x),b(y),c(z),h(5),threshold(71),alpha(a),beta(b),gamma(b),delta(c),eta(c),theta(a),ranks(a),output(file){
        if(a+b+c!=17)throw 1;
        budget=choose3(17)-405-choose3(a)-choose3(b)-choose3(c)-h*(a*b+b*c+a*c)+17*choose2(h+1);
        for(int i=0;i<17;++i)for(int j=i+1;j<17;++j)for(int k=j+1;k<17;++k)triples.push_back({i,j,k});
    }
    int penalty(int d){return (d-h)*(d-h-1)/2;}
    void test(){
        ++oriented;std::array<int,17> out{},adj{},degree{};std::array<std::array<int,17>,17> co{};
        auto arc=[&](int i,int j,bool forward){if(!forward)std::swap(i,j);out[i]|=1<<j;adj[i]|=1<<j;adj[j]|=1<<i;};
        for(int i=0;i<a;++i)for(int j=0;j<b;++j)arc(i,a+j,j<alpha[i]);
        for(int i=0;i<b;++i)for(int j=0;j<c;++j)arc(a+i,a+b+j,j<gamma[i]);
        for(int i=0;i<c;++i)for(int j=0;j<a;++j)arc(a+b+i,j,ranks[j]<eta[i]);
        // For a vertex v, the excluded triples through v comprise internal triples,
        // out-forks centered at v, and out-forks centered at an in-neighbor.
        for(int v=0;v<17;++v){
            int sz=v<a?a:v<a+b?b:c;
            int d=choose2(16)-choose2(sz-1)-choose2(std::popcount(unsigned(out[v])));
            for(int u=0;u<17;++u)if(out[u]>>v&1)d-=std::popcount(unsigned(out[u]))-1;
            if(d<threshold)return;
            degree[v]=d;
        }
        ++minimum_ok;
        std::array<U,11> bits{};int count=0;
        for(unsigned q=0;q<triples.size();++q){
            auto [i,j,k]=triples[q];int mask=(1<<i)|(1<<j)|(1<<k);bool ok=true;
            for(int v:{i,j,k})if(!(adj[v]&mask) || std::popcount(unsigned(out[v]&mask))>1)ok=false;
            if(ok){++count;bits[q/64]|=U(1)<<(q%64);++co[i][j];++co[j][i];++co[i][k];++co[k][i];++co[j][k];++co[k][j];}
        }
        if(count!=405)throw 2;
        for(int i=0;i<17;++i){int s=0;for(int j=0;j<17;++j)s+=co[i][j];if(s!=2*degree[i])throw 3;}
        std::array<U,17> hashes{};
        for(int i=0;i<17;++i)hashes[i]=degree[i];
        for(int round=0;round<2;++round){
            std::array<U,17> next{};
            for(int i=0;i<17;++i){std::vector<std::pair<U,int>> neighbors;
                for(int j=0;j<17;++j)if(i!=j)neighbors.push_back({hashes[j],co[i][j]});
                std::sort(neighbors.begin(),neighbors.end());U val=hashes[i]+17;
                for(auto [x,w]:neighbors){val=(val^x)*1099511628211uLL;val=(val^U(w))*1099511628211uLL;}
                next[i]=val;
            }hashes=next;
        }
        std::sort(hashes.begin(),hashes.end());U final=17;
        for(U x:hashes)final=(final^x)*1099511628211uLL;
        if(!signatures.insert(final).second)return;
        for(int z=10;z>=0;--z)output<<std::hex<<std::setw(16)<<std::setfill('0')<<bits[z];output<<"\n";
    }
    void allocate(int i,int used,int left){
        if(i==a){if(left==0)test();return;}
        for(int j=0;j<a;++j)if(!(used>>j&1)){
            if(j && theta[j-1]==theta[j] && !(used>>(j-1)&1))continue;
            if(i && alpha[i-1]==alpha[i] && ranks[i-1]>j)continue;
            int cost=penalty(alpha[i]+theta[j]);if(cost>left)continue;
            ranks[i]=j;allocate(i+1,used|(1<<j),left-cost);
        }
    }
    void rows(int layer,int i,int left) {
        auto& prior=layer==1?beta:delta;auto& r=layer==1?gamma:eta;int width=layer==1?c:a;
        if(i==int(r.size())){
            auto& v=layer==1?delta:theta;
            for(int j=0;j<width;++j)v[j]=std::count_if(r.begin(),r.end(),[&](int z){return z<=j;});
            if(layer==1)rows(2,0,left);else allocate(0,0,left);
            return;
        }
        int low=i && prior[i]==prior[i-1]?r[i-1]:0;
        for(int j=low;j<=width;++j){int loss=penalty(prior[i]+j);if(loss<=left){r[i]=j;rows(layer,i+1,left-loss);}}
    }
    void first(int i,int low){
        if(i==a){
            for(int j=0;j<b;++j)beta[j]=std::count_if(alpha.begin(),alpha.end(),[&](int v){return v<=j;});
            rows(1,0,budget);return;
        }
        for(int j=low;j<=b;++j){alpha[i]=j;first(i+1,j);}
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 1;Ferrers f(std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),argv[4]);f.first(0,0);
    std::cout<<"budget "<<f.budget<<" orientations "<<f.oriented<<" minimum>=71 "<<f.minimum_ok<<" signatures "<<f.signatures.size()<<"\n";
}

