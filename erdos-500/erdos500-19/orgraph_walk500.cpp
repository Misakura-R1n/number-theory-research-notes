// Search arbitrary orgraphs, then augment their tetrahedron-free triple systems.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>
using Bits=std::uint64_t;
using Triple=std::array<int,3>;
int C(int x){return x*(x-1)/2;}
int T(int n){int a=n/3,b=(n+1)/3,c=(n+2)/3;return a*b*c+C(a)*b+C(b)*c+C(c)*a;}
struct Walk {
    int n;Bits all;std::mt19937_64 rng;
    std::vector<Bits> out,in;
    int edges=0,cycles=0,best=0,best_aug=0,audits=0;
    int triple[3][3][3]={};
    std::ofstream record;
    Walk(int m,Bits seed,const char* file):n(m),all((Bits(1)<<n)-1),rng(seed),out(n),in(n),record(file) {
        for(int a=0;a<3;++a)for(int b=0;b<3;++b)for(int c=0;c<3;++c) {
            bool isolated=(!a&&!b)||(!a&&!c)||(!b&&!c);
            bool fork=(a==1&&b==1)||(a==2&&c==1)||(b==2&&c==2);
            triple[a][b][c]=!isolated&&!fork;
        }
    }
    Bits bit(int x)const{return Bits(1)<<x;}
    Bits absent(int x)const{return all&~(out[x]|in[x]|bit(x));}
    int arc(int u,int v)const{return out[u]&bit(v)?1:in[u]&bit(v)?2:0;}
    void set(int u,int v,int s) {
        out[u]&=~bit(v);in[v]&=~bit(u);out[v]&=~bit(u);in[u]&=~bit(v);
        if(s==1){out[u]|=bit(v);in[v]|=bit(u);}
        if(s==2){out[v]|=bit(u);in[u]|=bit(v);}
    }
    int adjacent_cycles(int u,int v)const {
        Bits x=out[v]&absent(u),y=in[u]&absent(v);int count=0;
        for(;x;x&=x-1)count+=std::popcount(out[std::countr_zero(x)]&y);
        return count;
    }
    int local_cycles(int u,int v,int s)const {
        if(s==1)return adjacent_cycles(u,v);
        if(s==2)return adjacent_cycles(v,u);
        Bits x=out[u]&in[v],y=out[v]&in[u];int count=0;
        for(;x;x&=x-1)count+=std::popcount(absent(std::countr_zero(x))&y);
        return count;
    }
    int face(int i,int j,int k)const{return triple[arc(i,j)][arc(i,k)][arc(j,k)];}
    std::pair<int,int> direct()const {
        int e=0,q=0;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k)if(face(i,j,k)){
            ++e;for(int l=k+1;l<n;++l)q+=face(i,j,l)&&face(i,k,l)&&face(j,k,l);
        }
        return {e,q};
    }
    void audit() {
        if(direct()!=std::make_pair(edges,cycles))throw std::logic_error("inconsistent orgraph count");
        ++audits;
    }
    void augment() {
        std::vector<std::vector<Bits>> links(n,std::vector<Bits>(n));
        auto add=[&](int i,int j,int k) {
            links[i][j]|=bit(k);links[i][k]|=bit(j);links[j][k]|=bit(i);
        };
        std::vector<Triple> missing;int ct=0;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k) {
            if(face(i,j,k)){add(i,j,k);++ct;}else missing.push_back({i,j,k});
        }
        if(ct!=edges || cycles)throw std::logic_error("invalid augmentation seed");
        std::shuffle(missing.begin(),missing.end(),rng);
        for(auto [i,j,k]:missing)if(!(links[i][j]&links[i][k]&links[j][k])){add(i,j,k);++ct;}
        if(ct<=best_aug)return;
        best_aug=ct;record<<"aug "<<ct<<" base "<<edges<<std::endl;
        if(ct<=T(n))return;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k)if(links[i][j]&bit(k)) {
            if(links[i][j]&links[i][k]&links[j][k])throw std::logic_error("tetrahedron");
            record<<i<<' '<<j<<' '<<k<<'\n';
        }
        record.flush();
    }
    void reset(int mode) {
        std::fill(out.begin(),out.end(),0);std::fill(in.begin(),in.end(),0);
        std::vector<int> part(n);
        for(int i=0;i<n;++i)part[i]=i%3;
        if(mode%5==1 && n>6)part[0]=1;
        if(mode%5==2 && n>6)part[1]=3;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
            int s=0;
            if(mode%5==3)s=rng()%3;
            else if(part[i]!=part[j])s=(part[i]+1)%3==part[j]?1:2;
            if(mode%5==4 && rng()%7==0)s=rng()%3;
            set(i,j,s);
        }
        auto [e,q]=direct();edges=e;cycles=q;
        if(!cycles){best=std::max(best,edges);augment();}
    }
    void run(int restarts,int steps) {
        std::uniform_real_distribution<> unit(0,1);
        for(int r=0;r<restarts && best_aug<=T(n);++r){
            reset(r);int accepted=0;
            double penalty=2.2+(r%4)*1.3;
            for(int it=1;it<=steps && best_aug<=T(n);++it){
                int i=rng()%n,j=rng()%(n-1);if(j>=i)++j;
                int old=arc(i,j),s=(old+1+rng()%2)%3,de=0;
                Bits a[]={absent(i),out[i],in[i]},b[]={absent(j),out[j],in[j]};
                for(int x=0;x<3;++x)for(int y=0;y<3;++y)
                    de+=(triple[s][x][y]-triple[old][x][y])*std::popcount(a[x]&b[y]);
                int dq=local_cycles(i,j,s)-local_cycles(i,j,old);
                double z=de-penalty*dq,temp=(0.22+1.45*(1.-double(it%5001)/5001.))*(1+.15*(r%3));
                if(z<0 && unit(rng)>=std::exp(z/temp))continue;
                set(i,j,s);edges+=de;cycles+=dq;++accepted;
                if(accepted%600==0)audit();
                if(!cycles && (edges>best || (edges>=best-n && accepted%41==0))) {
                    best=std::max(edges,best);augment();
                }
            }
            audit();
        }
        record<<"summary "<<n<<' '<<best<<' '<<best_aug<<' '<<audits<<std::endl;
        std::cout<<n<<" best FDF "<<best<<", augmented "<<best_aug<<", objective "<<T(n)+1<<", audits "<<audits<<std::endl;
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    int n=std::stoi(argv[1]);if(n<4 || n>62)return 2;
    Walk w(n,std::stoull(argv[2]),argv[5]);w.run(std::stoi(argv[3]),std::stoi(argv[4]));
}
