#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
using i64=std::int64_t;
using V=std::array<i64,4>;
using Matrix=std::array<V,4>;
struct Form {int arc,edges;std::array<int,4> out{};std::vector<std::array<int,2>> arcs;std::vector<std::array<int,3>> triples;};
i64 choose2(i64 n){return n*(n-1)/2;}
i64 turan(i64 n){i64 a=n/3,b=(n+1)/3,c=(n+2)/3;return a*b*c+choose2(a)*b+choose2(b)*c+choose2(c)*a;}
i64 diff(const Form& f,const V& w) {
    i64 n=0,s=0;for(int i=0;i<4;++i){n+=w[i];if(!f.out[i])s+=turan(w[i]);}
    for(auto [i,j]:f.arcs)s+=choose2(w[i])*w[j];
    for(auto [i,j,k]:f.triples)s+=w[i]*w[j]*w[k];
    return turan(n)-s;
}
std::vector<Form> forms(const char* path) {
    std::ifstream fp(path);int a,m;std::set<std::pair<int,int>> seen;
    std::vector<Form> list;std::vector<std::array<int,2>> ps;std::vector<std::array<int,3>> ts;
    for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){ps.push_back({i,j});for(int k=j+1;k<4;++k)ts.push_back({i,j,k});}
    while(fp>>a>>m) {
        if(seen.count({a,m}))continue;
        Form f;f.arc=a;f.edges=m;
        for(auto [i,j]:ps){int q=a%3;a/=3;if(q==0)continue;if(q==2)std::swap(i,j);f.arcs.push_back({i,j});f.out[i]++;}
        for(int i=0;i<4;++i)if(m>>i&1)f.triples.push_back(ts[i]);
        std::array<int,4> p{0,1,2,3};
        do{
            int T=0,M=0;
            for(auto [i,j]:f.arcs){
                std::array<int,2> edge{p[i],p[j]};int pow=1,dir=edge[0]<edge[1]?1:2;std::sort(edge.begin(),edge.end());
                for(auto e:ps){if(e==edge)break;pow*=3;}T+=pow*dir;
            }
            for(auto e:f.triples){for(int&i:e)i=p[i];std::sort(e.begin(),e.end());M|=1<<int(std::find(ts.begin(),ts.end(),e)-ts.begin());}
            seen.insert({T,M});
        }while(std::next_permutation(p.begin(),p.end()));
        list.push_back(f);
    }
    return list;
}
struct Difference {std::array<int,4> alpha;int degree;std::vector<std::pair<int,int>> terms;};
std::vector<Difference> differences;
std::vector<std::array<int,4>> points;
void init(){
    for(int a=0;a<=3;++a)for(int b=0;a+b<=3;++b)for(int c=0;a+b+c<=3;++c)
        for(int e=0;a+b+c+e<=3;++e)points.push_back({a,b,c,e});
    int comb[4][4]={{1,0,0,0},{1,1,0,0},{1,2,1,0},{1,3,3,1}};
    for(auto p:points){Difference d;d.alpha=p;d.degree=p[0]+p[1]+p[2]+p[3];
        for(unsigned j=0;j<points.size();++j){auto q=points[j];int coef=1;
            for(int i=0;i<4;++i)coef*=comb[p[i]][q[i]]*((p[i]-q[i])%2?-1:1);
            if(coef)d.terms.push_back({j,coef});
        }differences.push_back(d);
    }
}
struct MultIndex{std::array<int,4> a;std::array<int,4> prev;int degree;};
std::vector<MultIndex> multi;
int keys[14][14][14][14]{};
void init_multiplier(){
    for(int deg=0;deg<=12;++deg)for(int a=0;a<=deg;++a)for(int b=0;b<=deg-a;++b)for(int c=0;c<=deg-a-b;++c){
        int d=deg-a-b-c;
        keys[a][b][c][d]=multi.size();MultIndex node{{a,b,c,d},{-1,-1,-1,-1},deg};
        for(int i=0;i<4;++i)if(node.a[i]){
            auto v=node.a;--v[i];node.prev[i]=keys[v[0]][v[1]][v[2]][v[3]];
        }
        multi.push_back(node);
    }
}
bool positive_after_multiplier(const std::array<i64,35>& coefficients){
    std::array<__int128,1820> old{},next{};
    for(unsigned j=0;j<points.size();++j){auto p=points[j];old[keys[p[0]][p[1]][p[2]][p[3]]]=coefficients[j];}
    for(int deg=4;deg<=12;++deg){
        bool good=true;
        for(unsigned j=0;j<multi.size() && multi[j].degree<=deg;++j){
            auto& m=multi[j];auto val=old[j]*(1+m.degree);
            for(int i=0;i<4;++i)if(m.a[i])val+=m.a[i]*old[m.prev[i]];
            next[j]=val;if(val<0)good=false;
        }
        if(good)return true;
        std::swap(old,next);
    }
    return false;
}
struct Work {long long checked=0,closed=0,unresolved=0,witness=0,bound=0;int maxlevel=0;};
bool certify(const Form& f,const V& base,const Matrix& step,int depth,Work& w){
    ++w.checked;w.maxlevel=std::max(w.maxlevel,depth);
    i64 limits=0;
    for(int h=0;h<4;++h){limits+=base[h];for(int i=0;i<4;++i)limits+=3*step[i][h];}
    if(limits>60000){++w.bound;return false;}
    std::array<i64,35> values{};
    for(unsigned j=0;j<points.size();++j){
        V v=base;for(int i=0;i<4;++i)for(int h=0;h<4;++h)v[h]+=points[j][i]*step[i][h];
        values[j]=diff(f,v);
        if(values[j]<0){++w.witness;std::cout<<"WITNESS "<<f.arc<<" "<<f.edges<<" "<<v[0]<<" "<<v[1]<<" "<<v[2]<<" "<<v[3]<<"\n";return false;}
    }
    int neg=-1;std::array<i64,35> coefficients{};
    for(unsigned j=0;j<differences.size();++j){i64 val=0;for(auto [i,coef]:differences[j].terms)val+=coef*values[i];coefficients[j]=val;if(val<0 && (neg==-1 || differences[j].degree>differences[neg].degree))neg=j;}
    if(neg==-1 || (depth<=1 && positive_after_multiplier(coefficients))){++w.closed;return true;}
    if(depth>=5){
        static bool once=false;if(!once){once=true;for(auto e:base)std::cout<<e<<" ";for(auto v:step){std::cout<<"[";for(auto e:v)std::cout<<e<<",";std::cout<<"]";}for(unsigned j=0;j<points.size();++j){if(coefficients[j]<0){for(int e:points[j])std::cout<<e;std::cout<<":"<<coefficients[j]<<" ";}}std::cout<<"\n";}++w.unresolved;return false;}
    auto p=differences[neg].alpha;int i=-1,j=-1;
    if(differences[neg].degree==3){
        for(int h=0;h<4;++h)if(p[h] && (i==-1 || p[h]>p[i]))i=h;
        for(int h=0;h<4;++h)if(h!=i && p[h]){j=h;break;}
    }
    if(j>=0){
        Matrix left=step,right=step;
        for(int h=0;h<4;++h){left[i][h]+=step[j][h];right[j][h]+=step[i][h];}
        return certify(f,base,left,depth+1,w) && certify(f,base,right,depth+1,w);
    }
    for(int h=0;h<4;++h)if(p[h]){i=h;break;}
    if(i<0)throw 1;
    Matrix zero=step;zero[i]={};V shift=base;
    for(int h=0;h<4;++h)shift[h]+=step[i][h];
    return certify(f,base,zero,depth+1,w) && certify(f,shift,step,depth+1,w);
}
int main(int argc,char**argv){if(argc!=3)return 2;auto fs=forms(argv[1]);init();init_multiplier();std::ofstream result(argv[2]);
    for(const auto&f:fs){std::array<int,4> p{0,1,2,3};Work w;int cases=0,missed=0;
        do{for(int r=0;r<81;++r){int digits=r,base=1;V v{};Matrix m{};
            for(int j=0;j<4;++j){base+=digits%3;digits/=3;v[p[j]]=base;for(int i=0;i<=j;++i)m[i][p[j]]=3;}
            ++cases;if(!certify(f,v,m,0,w))++missed;
        }}while(std::next_permutation(p.begin(),p.end()));
        result<<f.arc<<" "<<f.edges<<" "<<cases<<" "<<missed<<" "<<w.checked<<" "<<w.closed<<" "<<w.unresolved<<" "<<w.witness<<" "<<w.bound<<" "<<w.maxlevel<<std::endl;
    }
    return 0;
}
