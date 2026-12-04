// Positive orthant certificates for the residual five-block substitution problem.
#define main parent_five_main
#include "five_uniform_polys.cpp"
#undef main
#include <cmath>
#include <set>
#include <tuple>
#include <string>
#include <cstdlib>
#include <random>

using Ray=std::array<T,6>;
struct Entry{int i,j,k;};
std::vector<Entry> idx;
int ix[6][6][6], nx[6][6][56];
std::vector<V> groups;
std::vector<std::vector<std::array<int,6>>> liftpred;
struct Shape {
    int arc[5][5]{}, edge[5][5][5]{}, sinc=0;
    explicit Shape(const Form&f):sinc(f.sink){
        for(auto [i,j]:f.arcs)arc[i][j]=1;
        for(auto [i,j,k]:f.es)edge[i][j][k]=1;
    }
};
struct Opt{int tag,i,j,sinks,residue[5]{},total=0;V grp{};};
using Arr=std::array<T,56>;
std::vector<Ray> probes;
int add[6][6][6],add2[6][6],add1[6];
void init_cones(){
    for(int k=0;k<6;k++)for(int j=0;j<=k;j++)for(int i=0;i<=j;i++){
        V dummy{};int id=idx.size();idx.push_back({i,j,k});
        ix[i][j][k]=ix[i][k][j]=ix[j][i][k]=ix[j][k][i]=ix[k][i][j]=ix[k][j][i]=id;
    }
    for(int code=0;code<81;code++){
        V g{};int t=code,seen=1;for(int i=1;i<5;i++){g[i]=t%3;seen|=1<<g[i];t/=3;}
        if(seen==7)groups.push_back(g);
    }
    std::map<Ray,int> pre;for(int h=0;h<56;h++){auto [i,j,k]=idx[h];Ray v{};v[i]++;v[j]++;v[k]++;pre[v]=h;}
    for(int d=4;d<=6;d++){
        std::set<Ray> nkeys;for(auto [v,_]:pre)for(int i=0;i<6;i++){auto w=v;w[i]++;nkeys.insert(w);}
        std::map<Ray,int> next;std::vector<std::array<int,6>> entries;
        for(auto v:nkeys){std::array<int,6> row{};row.fill(-1);int pos=0;
            for(int i=0;i<6;i++)if(v[i]){int m=v[i];v[i]--;for(int h=0;h<m;h++)row[pos++]=pre.at(v);v[i]++;}
            next[v]=int(entries.size());entries.push_back(row);
        }liftpred.push_back(entries);pre=next;
    }
    std::map<Ray,int> ids;
    auto probe=[&](Ray r){auto[it,inserted]=ids.emplace(r,probes.size());if(inserted)probes.push_back(r);return it->second;};
    for(int i=0;i<6;i++){
        Ray r{};r[i]++;add1[i]=probe(r);
        for(int j=0;j<6;j++){
            r[j]++;add2[i][j]=probe(r);
            for(int k=0;k<6;k++){r[k]++;add[i][j][k]=probe(r);r[k]--;}
            r[j]--;
        }
    }
}
T scalarT(T n,T z,int residue,int mode,bool size_one=false){
    T p=n*n*(5*n-9*z);
    if(mode<0)return p-6*n*z*z+8*z*z*z;
    if(mode>0)return p+(size_one?4*z*z*z:0);
    return p+(residue==0?0: -6*n*z*z+(residue==1?10:8)*z*z*z);
}
T score(const Shape&f,H w,T z,int sinks,const int*rs,int mode,int may_one){
    T out=0;
    for(int i=0;i<5;i++){
        if((sinks>>i)&1)out+=scalarT(w[i],z,rs[i],mode,may_one>>i&1);
        for(int j=0;j<5;j++)if(f.arc[i][j])out+=27*w[i]*(w[i]-z)*w[j];
        for(int j=i+1;j<5;j++)for(int k=j+1;k<5;k++)if(f.edge[i][j][k])out+=54*w[i]*w[j]*w[k];
    }
    return out;
}
std::vector<Arr> get_polys(const Form&f,const V&order,int res){
    bool exact=res>=0;H base{};int off=1,r=res;Shape shp(f);Opt curr{0,0,0,f.sink};int one=0;
    for(int t=0;t<5;t++){
        if(exact){off+=r%3;r/=3;}
        base[order[t]]=off;one|=(off==1)<<order[t];curr.residue[order[t]]=off%3;curr.total=(curr.total+off)%3;
    }
    std::vector<Opt> opts{curr};
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j){
        Opt o=curr;o.tag=1;o.i=i;o.j=j;o.sinks=f.remaining_sinks(i);o.residue[j]=(o.residue[j]+o.residue[i])%3;
        opts.push_back(o);
    }
    for(auto g:groups){Opt o=curr;o.tag=2;o.grp=g;opts.push_back(o);}
    std::vector<H> ws;std::vector<T> old;
    for(auto v:probes){H w{};T step=0;for(int j=0;j<5;j++){step+=v[1+j]*(exact?3:1);w[order[j]]=v[0]*base[order[j]]+step;}
        ws.push_back(w);old.push_back(score(shp,w,v[0],f.sink,curr.residue,exact?0:1,one));
    }
    std::vector<Arr> forms;
    for(auto o:opts){std::vector<T> val;int pr=0;
        for(auto w:ws){T z=probes[pr][0],x=0;
            if(o.tag==0){T n=0;for(auto e:w)n+=e;x=scalarT(n,z,o.total,exact?0:-1);}
            else if(o.tag==1){w[o.j]+=w[o.i];w[o.i]=0;x=score(shp,w,z,o.sinks,o.residue,exact?0:-1,0);}
            else{T a[3]{};for(int j=0;j<5;j++)a[o.grp[j]]+=w[j];x=54*a[0]*a[1]*a[2];
                for(int j=0;j<3;j++)x+=27*a[j]*(a[j]-z)*a[(j+1)%3];}
            val.push_back(x-old[pr++]);
        }
        Arr a;for(int h=0;h<56;h++){auto [i,j,k]=idx[h];a[h]=val[add[i][j][k]]-val[add2[i][j]]-val[add2[i][k]]-val[add2[j][k]]+val[add1[i]]+val[add1[j]]+val[add1[k]];}
        forms.push_back(a);
    }
    return forms;
}
struct Tree{int i=-1,j=-1,opt=-1;};
std::vector<Tree> proof;
long long nodes;
int lim_nodes=6000;
bool elevate(const Arr&a,int&level){
    std::array<T,500> u{},v{};std::copy(a.begin(),a.end(),u.begin());
    for(int k=0;k<3;k++){bool all=true;int t=0;
        for(auto row:liftpred[k]){T sum=0;for(int j=0;j<4+k;j++)sum+=u[row[j]];v[t++]=sum;if(sum<0)all=false;}
        if(all){level=k+1;return true;}u.swap(v);
    }
    return false;
}
int strategy=0;
unsigned seed=0;
std::mt19937 randomizer;
double noise(){return seed?.25+2.*double(randomizer())/randomizer.max():1;}
bool debug=false;
bool lattice=false;
bool search(const std::vector<Arr>&ps,int depth,std::array<double,6> lengths={1,1,1,1,1,1},Ray heights={1,0,0,0,0,0}){
    if(++nodes>lim_nodes)return false;
    if(lattice){int large=0,total=0;for(T h:heights){large+=h>1;total+=h>0;}
        if(large || total>1){int mark=proof.size();proof.push_back({8,0,-1});
            for(int anchor=0;anchor<6;anchor++)if(heights[anchor]==1){
                auto restricted=ps;for(int h=0;h<56;h++){auto [i,j,k]=idx[h];if((heights[i]&&i!=anchor)||(heights[j]&&j!=anchor)||(heights[k]&&k!=anchor))for(auto&q:restricted)q[h]=0;}
                Ray hs{};hs[anchor]=1;if(!search(restricted,depth,lengths,hs)){proof.resize(mark);return false;}
            }return true;
        }
    }
    double scale[56];for(int h=0;h<56;h++){auto [i,j,k]=idx[h];scale[h]=strategy>=5 ? 1/(lengths[i]*lengths[j]*lengths[k]):1;}
    int bp=-1;double best=1e300;for(unsigned p=0;p<ps.size();p++){
        double deficit=0,mag=1;int neg=0;
        for(int h=0;h<56;h++){double val=ps[p][h]*scale[h];mag=std::max(mag,std::abs(val));if(val<0){deficit-=val;neg++;}}
        if(!neg){proof.push_back({-1,-1,int(p)});return true;}
        bool diag=true;for(int i=0;i<6;i++)if(ps[p][ix[i][i][i]]<0){deficit+=mag*100;diag=false;}
        if(diag && neg<=20){int level=0;if(elevate(ps[p],level)){proof.push_back({-1,-1,int(p)+100*level});return true;}}
        double rank=deficit/mag+.01*neg;
        if(strategy==1)rank=neg+.02*deficit/mag;
        if(strategy==2 && p==0)rank*=.1;
        if(strategy==3 && p==0 && diag)rank*=.000001;
        if(strategy==4 && diag)rank=neg*100+deficit/mag;
        if(strategy==6 && p==0)rank*=.1;
        if(strategy==7 && p==0 && diag)rank*=.00001;
        rank*=noise();
        if(rank<best){best=rank;bp=p;}
    }
    if(depth==0){if(debug){std::cerr<<"failure pick "<<bp<<"\n";for(int h=0;h<56;h++)if(ps[0][h]<0){auto[i,j,k]=idx[h];std::cerr<<i<<j<<k<<":"<<ps[0][h]<<" ";}std::cerr<<"\n";}return false;}
    auto&a=ps[bp];double pv[6][6]{};
    for(int h=0;h<56;h++)if(a[h]<0){auto [i,j,k]=idx[h];int vv[3]={i,j,k};
        for(int u=0;u<3;u++)for(int v=u+1;v<3;v++)if(vv[u]!=vv[v])pv[vv[u]][vv[v]]+=std::abs(double(a[h]))*scale[h];
    }
    int pi=-1,pj=-1;double vbest=0;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){double value=pv[i][j]*noise();if(value>vbest){vbest=value;pi=i;pj=j;}}
    if(pi<0){if(debug)std::cerr<<"no split pick "<<bp<<"\n";return false;}
    int mark=proof.size();proof.push_back({pi,pj,-1});
    for(int dir=0;dir<2;dir++){
        int i=dir?pj:pi,j=dir?pi:pj;
        std::vector<Arr> sub(ps.size());
        for(unsigned z=0;z<ps.size();z++){
            auto&b=sub[z];auto&a=ps[z];
            for(int h=0;h<56;h++){auto [x,y,k]=idx[h];T v=a[h];
                if(x==i)v+=a[ix[j][y][k]];if(y==i)v+=a[ix[x][j][k]];if(k==i)v+=a[ix[x][y][j]];
                if(x==i&&y==i)v+=a[ix[j][j][k]];if(x==i&&k==i)v+=a[ix[j][y][j]];if(y==i&&k==i)v+=a[ix[x][j][j]];
                if(x==i&&y==i&&k==i)v+=a[ix[j][j][j]];b[h]=v;
            }
        }
        auto ls=lengths;ls[i]+=ls[j];auto hs=heights;hs[i]+=hs[j];if(!search(sub,depth-1,ls,hs)){if(debug)std::cerr<<" d"<<depth<<" replace "<<i<<" with +"<<j<<"\n";proof.resize(mark);return false;}
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=7 && argc!=8)return 1;setup();init_cones();int depth=std::atoi(argv[4]),cap=std::atoi(argv[5]);lim_nodes=std::atoi(argv[6]);
    debug=std::getenv("FIVE_CONE_TRACE")!=nullptr;lattice=std::getenv("FIVE_LATTICE")!=nullptr;if(std::getenv("FIVE_STRATEGY"))strategy=std::atoi(std::getenv("FIVE_STRATEGY"));
    if(std::getenv("FIVE_SEED"))seed=std::atoi(std::getenv("FIVE_SEED"));randomizer.seed(seed);
    std::ifstream inp(argv[1]);std::ofstream out(argv[2]),cert(argv[3]);int t,m,p,r;std::set<std::tuple<int,int,int>> seen;
    std::set<std::tuple<int,int,int>> allow;
    if(argc==8){std::ifstream src(argv[7]);while(src>>t>>m>>p)allow.emplace(t,m,p);}
    int good=0,bad=0;long long count=0;
    while(inp>>t>>m>>p>>r){if(argc==8){if(!allow.count({t,m,p}))continue;}else{if(!seen.emplace(t,m,p).second)continue;r=-1;}
        Form f(t,m);auto polys=get_polys(f,perms[p],r);nodes=0;proof.clear();
        if(search(polys,depth)){
            cert<<t<<" "<<m<<" "<<p<<" "<<r;for(auto a:proof)cert<<" "<<(a.opt>=0?100+a.opt:a.i*6+a.j);cert<<"\n";good++;
        }else{out<<t<<" "<<m<<" "<<p;if(argc==8)out<<" "<<r;out<<"\n";bad++;}
        count+=nodes;if((good+bad)%100==0)std::cerr<<good<<" ok "<<bad<<" open\n";
        if(cap && good+bad>=cap)break;
    }
    std::cout<<good<<" ok "<<bad<<" open nodes "<<count<<"\n";
}
