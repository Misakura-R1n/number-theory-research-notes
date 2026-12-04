#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifndef EXTENSION_ORDER
#define EXTENSION_ORDER 18
#endif
constexpr int N=EXTENSION_ORDER;
constexpr unsigned all=(1U<<N)-1;
using Rows=std::array<unsigned,N>;
using Deg=std::array<int,N>;
int pc(unsigned x){return std::popcount(x);}
int first(unsigned x){return std::countr_zero(x);}
int ways[N+1][N+1]{};
struct State{Rows chosen{},can{};int total=0;};
struct Search{
    int target=88, M=0;
    long long nodes=0,nb=0,maxnodes,classes=0;
    bool stopped=false;
    unsigned through[N][N]{};
    int cg[N][N]{};
    Deg minimum{};
    int bounds[N][N]{};
    void (*accept)(const unsigned*)=nullptr;
    std::vector<std::pair<int,std::vector<Deg>>> pivotgens;
    Rows result{};

    void load(std::istream& in){
        std::string hex;in>>hex;
        int k=0,e=0;
        for(int a=0;a<N;++a)for(int b=a+1;b<N;++b)for(int c=b+1;c<N;++c,++k){
            int j=hex.size()-1-k/4;
            if(j<0)continue;
            char ch=hex[j];
            int x=ch<='9'?ch-'0':ch-'a'+10;
            if(!(x>>(k%4)&1))continue;
            ++e;
            for(auto t:{std::array<int,3>{a,b,c},{b,c,a},{c,a,b}}){
                through[t[0]][t[1]]|=1U<<t[2];through[t[1]][t[0]]|=1U<<t[2];
                ++cg[t[0]][t[1]];++cg[t[1]][t[0]];
            }
        }
        if(e!=486)std::abort();
        int nv;in>>nv;
        for(int j=0;j<nv;++j){
            int v,ng;in>>v>>ng;
            std::vector<Deg> gen(ng);
            for(auto& p:gen)for(int& x:p)in>>x;
            pivotgens.push_back({v,gen});
        }
    }
    bool walk(State s,unsigned live) {
        if(++nodes>maxnodes){stopped=true;return false;}
        if(s.total>target)return false;
        Deg actual{},lo{},up{},capacity{};
        for(int i=0;i<N;++i){
            actual[i]=pc(s.chosen[i]);
            capacity[i]=pc(s.can[i]&live);
            lo[i]=std::max(minimum[i],actual[i]);up[i]=std::min(M,actual[i]+capacity[i]);
            if(lo[i]>up[i])return false;
        }
        // Deleting old i,j leaves at most 405 triples; use current upper
        // bounds to force degree lower bounds and disallow pairs at equality.
        for(int i=0;i<N;++i)for(int j=i+1;j<N;++j){
            int b=bounds[i][j];
            int present=s.chosen[i]>>j&1;
            int sum=up[i]+up[j];
            if(sum<b+present)return false;
            lo[i]=std::max(lo[i],b+present-up[j]);
            lo[j]=std::max(lo[j],b+present-up[i]);
            if(sum==b && (s.can[i]>>j&1)){
                s.can[i]&=~(1U<<j);s.can[j]&=~(1U<<i);
            }
        }
        int total_lo=0,total_up=0;
        for(int i=0;i<N;++i){
            capacity[i]=pc(s.can[i]&live);
            up[i]=std::min(up[i],actual[i]+capacity[i]);
            if(lo[i]>up[i])return false;
            total_lo+=lo[i];total_up+=up[i];
        }
        if(total_lo>2*target || total_up<2*target)return false;
        if(!live){
            if(s.total==target){
                if(accept){accept(s.chosen.data());return false;}
                result=s.chosen;return true;
            }
            return false;
        }
        unsigned saturated=0;
        for(unsigned it=live;it;it&=it-1){
            int i=first(it);
            int old_lo=lo[i];
            lo[i]=std::max(lo[i],2*target-(total_up-up[i]));
            up[i]=std::min(up[i],2*target-(total_lo-old_lo));
            if(lo[i]>up[i])return false;
            if(capacity[i]==lo[i]-actual[i])saturated|=1U<<i;
        }
        int row=-1,best=1000000,rmin=0,rmax=0;
        for(unsigned it=live;it;it&=it-1){
            int i=first(it);
            unsigned opts=live&s.can[i], required=opts&saturated;
            int must=pc(required), free=pc(opts^required);
            int mi=std::max(0,lo[i]-actual[i]-must);
            int ma=std::min(free,up[i]-actual[i]-must);
            if(ma<mi)return false;
            int sum=0;for(int k=mi;k<=ma;++k)sum+=ways[free][k];
            if(sum<best){best=sum;row=i;rmin=mi;rmax=ma;}
        }
        unsigned opts=live&s.can[row],req=opts&saturated,free=opts^req;
        unsigned rem=live^(1U<<row);
        for(unsigned sub=free;;sub=(sub-1)&free){
            int k=pc(sub);
            if(k>=rmin && k<=rmax){
                unsigned keep=sub|req;
                State t=s;
                t.chosen[row]|=keep;t.total+=pc(keep);
                t.can[row]=0;
                for(unsigned it=rem;it;it&=it-1)t.can[first(it)]&=~(1U<<row);
                for(unsigned it=keep;it;it&=it-1){
                    int i=first(it);
                    t.chosen[i]|=1U<<row;
                    t.can[i]&=~(keep&through[row][i]);
                }
                if(walk(t,rem))return true;
                if(stopped)return false;
            }
            if(!sub)break;
        }
        return false;
    }
    bool test(int v,unsigned S){
        ++classes;
        unsigned live=all^(1U<<v);
        State s;
        s.total=M;s.chosen[v]=S;
        for(unsigned it=live;it;it&=it-1){
            int i=first(it);
            s.can[i]=live^(1U<<i);
            if(S>>i&1){s.chosen[i]=1U<<v;s.can[i]&=~(S&through[v][i]);}
        }
        return walk(s,live);
    }
    bool allpivots(int low,int high,bool regular18=true){
        if(regular18)for(int i=0;i<N;++i){
                minimum[i]=target-81;
                for(int j=0;j<N;++j)bounds[i][j]=target-81+cg[i][j];
            }
        for(const auto& [v,gen]:pivotgens){
            std::vector<unsigned char> seen(1U<<N);
            unsigned dom=all^(1U<<v);
            for(unsigned S=dom;;S=(S-1)&dom){
                M=pc(S);
                if(low<=M && M<=high && !seen[S]){
                    std::vector<unsigned> orbit{S};seen[S]=1;
                    for(std::size_t q=0;q<orbit.size();++q)for(const auto& p:gen){
                        unsigned image=0;
                        for(unsigned it=orbit[q];it;it&=it-1)image|=1U<<p[first(it)];
                        if(!seen[image]){seen[image]=1;orbit.push_back(image);}
                    }
                    nb+=orbit.size();
                    if(test(v,S))return true;
                    if(stopped)return false;
                }
                if(!S)break;
            }
        }
        return false;
    }
};
#ifndef EXTENSION_LIBRARY
int main(int argc,char**argv){
    if(argc<5)return 2;
    for(int i=0;i<=N;++i){ways[i][0]=ways[i][i]=1;for(int j=1;j<i;++j)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];}
    Search s;std::ifstream f(argv[1]);if(!f)return 2;s.load(f);
    s.maxnodes=std::stoll(argv[4]);if(argc==6)s.target=std::stoi(argv[5]);
    auto start=std::chrono::steady_clock::now();
    bool got=s.allpivots(std::stoi(argv[2]),std::stoi(argv[3]));
    std::cout<<argv[1]<<" maxdegree "<<argv[2]<<"-"<<argv[3]<<" classes "<<s.classes<<" nodes "<<s.nodes
        <<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
        <<" result "<<(got?"SAT":s.stopped?"UNKNOWN":"UNSAT")<<std::endl;
    if(got){std::cout<<"link";for(unsigned row:s.result)std::cout<<" "<<row;std::cout<<std::endl;}
}
#endif
