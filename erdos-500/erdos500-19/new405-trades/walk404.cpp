#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
#ifndef TRADE_ORDER
#define TRADE_ORDER 17
#endif
#ifndef TRADE_MIN_DEGREE
#define TRADE_MIN_DEGREE 71
#endif
constexpr int N=TRADE_ORDER,L=N*(N-1)*(N-2)/6,MINIMUM=TRADE_MIN_DEGREE;
using Triple=std::array<int,3>;
using Image=std::array<uint64_t,(L+63)/64>;
std::array<Triple,L> face;
int id[N][N][N];
struct Hash {
    size_t operator()(Image const& x)const {
        uint64_t h=17;
        for(auto v:x)h=(h^v)*0x9e3779b97f4a7c15ULL+(h>>29);
        return h;
    }
};
struct Graph {
    Image bits{};
    uint32_t adj[N][N]{};
    int degree[N]{};
    bool has(int j)const{return bits[j/64]>>(j%64)&1;}
    void change(int j,int by){
        auto [a,b,c]=face[j];
        bits[j/64]^=uint64_t(1)<<(j%64);
        for(int x:face[j])degree[x]+=by;
        for(auto [i,k,v]:{Triple{a,b,c},Triple{a,c,b},Triple{b,c,a}}){
            adj[i][k]^=1u<<v;adj[k][i]^=1u<<v;
        }
    }
    unsigned blockers(int j)const{
        auto [a,b,c]=face[j];return adj[a][b]&adj[a][c]&adj[b][c];
    }
    unsigned lows()const{
        unsigned m=0;for(int i=0;i<N;i++)if(degree[i]<MINIMUM)m|=1u<<i;
        return m;
    }
    bool repairable(int j,unsigned low)const{
        for(int x:face[j]){if(degree[x]<70)return false;low&=~(1u<<x);}
        return !low;
    }
    int penalty_change(int j,int h)const{
        int out=0;
        for(int a:face[j])if(std::find(face[h].begin(),face[h].end(),a)==face[h].end() && degree[a]<71)out--;
        for(int a:face[h])if(std::find(face[j].begin(),face[j].end(),a)==face[j].end() && degree[a]<=71)out++;
        return out;
    }
    std::string hex()const{
        const char* tab="0123456789abcdef";std::string v;
        for(int j=L/4-1;j>=0;j--){int k=(bits[j/16]>>(4*(j%16)))&15;if(k||!v.empty())v.push_back(tab[k]);}
        return v;
    }
};
Graph parse(std::string const& s){
    Graph g;int j=0;
    for(auto it=s.rbegin();it!=s.rend();it++,j+=4){
        int c=*it>'9'?*it-'a'+10:*it-'0';
        for(int k=0;k<4;k++)if(c>>k&1)g.change(j+k,1);
    }
    return g;
}
#ifndef WALK404_GRAPH_ONLY
int main(int argc,char**argv){
    if(argc!=7&&argc!=8)return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[2]);int paths=std::stoi(argv[3]),steps=std::stoi(argv[4]),cap=std::stoi(argv[5]);std::mt19937 gen(std::stoul(argv[6]));
    std::ofstream maximal404;
    if(argc==8)maximal404.open(argv[7]);
    int j=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
        face[j]={a,b,c};Triple p=face[j];do{id[p[0]][p[1]][p[2]]=j;}while(std::next_permutation(p.begin(),p.end()));j++;
    }
    std::unordered_set<Image,Hash> found;
    int source=0;long long states=0,repairs=0;
    std::string h;
    while(in>>h){
        Graph base=parse(h);found.insert(base.bits);
        int exported=0;
        std::vector<int> starting;for(int t=0;t<L;t++)if(base.has(t))starting.push_back(t);
        if(starting.size()!=405)return 3;
        for(int walk=0;walk<paths;walk++){
            Graph g=base;int initial=starting[gen()%starting.size()];g.change(initial,-1);int prevAdd=-1,prevDel=initial;
            for(int step=0;step<steps;step++){
                states++;auto low=g.lows();int chosenAdd=-1,chosenDel=-1;unsigned total=0;bool completions=false;
                auto add_move=[&](int t,int rem,int factor){
                    if(t==prevDel&&rem==prevAdd)return;
                    int delta=g.penalty_change(t,rem);
                    static constexpr int score[7]={729,243,81,27,9,3,1};
                    unsigned weight=factor*score[std::clamp(delta+3,0,6)];
                    total+=weight;if(gen()%total<weight){chosenAdd=t;chosenDel=rem;}
                };
                for(int t=0;t<L;t++)if(!g.has(t)){
                    auto m=g.blockers(t);
                    if(!m){
                        completions=true;
                        repairs++;
                        if(g.repairable(t,low)){
                            g.change(t,1);
                            if(found.insert(g.bits).second){out<<source<<" "<<walk<<" "<<step<<" "<<t<<" "<<g.hex()<<"\n";if(int(found.size())>=cap)return 0;}
                            g.change(t,-1);
                        }
                        // Moving the hole to several other old faces crosses shallow local plateaus.
                        for(int k=0;k<4;k++){int rem=gen()%L;while(!g.has(rem))rem=gen()%L;add_move(t,rem,1);}
                    } else if(std::has_single_bit(m)){
                        int v=std::countr_zero(m);auto [a,b,c]=face[t];
                        for(int rem:{id[a][b][v],id[a][c][v],id[b][c][v]})add_move(t,rem,6);
                    }
                }
                if(argc==8 && !completions && exported<20 && step>=6 && step%9==1){
                    maximal404<<source<<" "<<walk<<" "<<step<<" "<<g.hex()<<"\n";exported++;
                }
                if(chosenAdd<0)break;
                g.change(chosenDel,-1);g.change(chosenAdd,1);prevAdd=chosenAdd;prevDel=chosenDel;
            }
        }
        source++;
    }
    std::cout<<"sources "<<source<<" visited 404 states "<<states<<" available repairs "<<repairs<<" distinct labelled repairs including seeds "<<found.size()<<"\n";
}
#endif
