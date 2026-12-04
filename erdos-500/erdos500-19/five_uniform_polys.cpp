#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <map>
using T=std::int64_t;
using V=std::array<int,5>;
using H=std::array<T,5>;
std::vector<std::array<int,2>> pairs;
std::vector<std::array<int,3>> triples;
std::vector<V> perms,pts;
std::vector<std::vector<std::pair<int,int>>> forward;
std::vector<V> all;std::map<V,int> ids;std::vector<std::array<int,5>> pred;
T poly(T n){return n*n*(5*n-9);}
T t54(T n){int r=n%3;return poly(n)+(r?-6*n+(r==1?10:8):0);}
struct Form{
    int code,mask,sink=0;
    std::vector<std::array<int,2>> arcs;std::vector<std::array<int,3>> es;
    Form(int t,int m):code(t),mask(m){
        sink=31;for(auto [a,b]:pairs){int q=t%3;t/=3;if(!q)continue;if(q==2)std::swap(a,b);arcs.push_back({a,b});sink&=~(1<<a);}
        for(unsigned h=0;h<triples.size();++h)if(m>>h&1)es.push_back(triples[h]);
    }
    T bound(const H&w,int with,int mode,int multibase)const{
        T s=0;for(auto [a,b]:arcs)s+=27*w[a]*(w[a]-1)*w[b];
        for(auto [a,b,c]:es)s+=54*w[a]*w[b]*w[c];
        for(int i=0;i<5;++i)if(with>>i&1) {
            T n=w[i];s+=mode==0?t54(n):poly(n)+(mode>0?(multibase>>i&1?0:4):-6*n+(multibase>>i&1?8:0));
        }
        return s;
    }
    int remaining_sinks(int deleted)const{
        int s=31^(1<<deleted);for(auto [a,b]:arcs)if(a!=deleted && b!=deleted)s&=~(1<<a);return s;
    }
};
void gen(int j,int left,V&v,std::vector<V>&out){
    if(j==4){v[j]=left;out.push_back(v);return;}
    for(int x=0;x<=left;++x){v[j]=x;gen(j+1,left-x,v,out);}
}
void setup(){
    for(int i=0;i<5;++i)for(int j=i+1;j<5;++j){pairs.push_back({i,j});for(int k=j+1;k<5;++k)triples.push_back({i,j,k});}
    V p{0,1,2,3,4};do{perms.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
    V q{};for(int d=0;d<=8;++d)gen(0,d,q,all);for(unsigned i=0;i<all.size();++i)ids[all[i]]=i;
    pts.assign(all.begin(),all.begin()+56);
    int binom[4][4]={{1,0,0,0},{1,1,0,0},{1,2,1,0},{1,3,3,1}};
    for(auto a:pts){std::vector<std::pair<int,int>> list;for(int j=0;j<56;++j){int f=1;for(int i=0;i<5;++i)f*=binom[a[i]][pts[j][i]]*((a[i]-pts[j][i])%2?-1:1);if(f)list.push_back({j,f});}forward.push_back(list);}
    for(auto a:all){std::array<int,5> prev{};for(int i=0;i<5;++i)if(a[i]){--a[i];prev[i]=ids.at(a);++a[i];}pred.push_back(prev);}
}
bool coeffcheck(const std::array<T,56>&y,int maxdeg){
    std::array<T,1300> c{},v{};bool ok=true;
    for(int j=0;j<56;++j){T t=0;for(auto [i,f]:forward[j])t+=y[i]*f;c[j]=t;if(t<0)ok=false;}
    if(ok)return true;
    int end=56;
    for(int degree=4;degree<=maxdeg;++degree){end=end*(degree+5)/degree;ok=true;
        for(int j=0;j<end;++j){T t=c[j];for(int i=0;i<5;++i)if(all[j][i])t+=all[j][i]*(c[j]+c[pred[j][i]]);v[j]=t;if(t<0)ok=false;}
        if(ok)return true;std::swap(v,c);
    }
    return false;
}
bool sector(const Form& f,const V& order,int residue,bool exact,int deg,int& kind){
    std::array<H,56> ws;std::array<T,56> prev,y;V base{};int p=residue,acc=1,multi=0;
    for(int h=0;h<5;++h){if(exact){acc+=p%3;p/=3;}base[order[h]]=acc;if(acc>=2)multi|=1<<order[h];}
    for(int j=0;j<56;++j){int inc=0;T n=0;
        for(int h=0;h<5;++h){inc+=pts[j][h]*(exact?3:1);int i=order[h];ws[j][i]=base[i]+inc;n+=ws[j][i];}
        prev[j]=f.bound(ws[j],f.sink,exact?0:1,multi);y[j]=(exact?t54(n):poly(n)-6*n+8)-prev[j];
        if(exact && y[j]<0){std::cerr<<"COUNTEREXAMPLE "<<f.code<<" "<<f.mask<<" ";for(auto x:ws[j])std::cerr<<x<<" ";std::cerr<<"\n";std::exit(2);}
    }
    if(coeffcheck(y,deg)){kind=0;return true;}
    for(int rem=0;rem<5;++rem)for(int dest=0;dest<5;++dest)if(rem!=dest){
        int sinks=f.remaining_sinks(rem);
        for(int j=0;j<56;++j){H v=ws[j];v[dest]+=v[rem];v[rem]=0;
            y[j]=f.bound(v,sinks,exact?0:-1,multi|(1<<dest))-prev[j];
        }
        if(y[0]>=0 && coeffcheck(y,deg)){kind=1;return true;}
    }
    return false;
}
int main(int argc,char**argv){if(argc!=4)return 1;setup();std::ifstream inp(argv[1]);std::ofstream out(argv[2]);int t,m,u;long long done[3]{},sectors=0;
    bool exact=std::stoi(argv[3])!=0;
    while(inp>>t>>m>>u){Form f(t,m);for(int r=0;r<(exact?243:1);++r){int kind=2;
        if(!sector(f,perms[u],r,exact,6,kind))out<<t<<" "<<m<<" "<<u<<(exact?" ":"")<<(exact?std::to_string(r):std::string())<<"\n";
        ++done[kind];++sectors;
    }}
    std::cout<<sectors<<" direct "<<done[0]<<" merge "<<done[1]<<" outstanding "<<done[2]<<"\n";
}
