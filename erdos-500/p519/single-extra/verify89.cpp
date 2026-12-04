// Complete row search on an 18-vertex link, with an optional fixed pair mask.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
using namespace std;
constexpr int N=18;
using Mask=uint32_t;
using Rows=array<Mask,N>;
using Deg=array<int,N>;
constexpr Mask ALL=(1U<<N)-1;
int pop(Mask m){return popcount(m);}
int first(Mask m){return countr_zero(m);}
int choose[N+1][N+1];

struct State{Rows on{},free{};int count=0;};
struct Engine {
    int edges,goal,ex18,ex17,olddeg[N]{},pairbound[N][N]{};
    Mask through[N][N]{};
    long long nodes=0,leaves=0;
    Deg floor{},ceil{};
    Rows result{};

    bool set_row(State& next,int x,Mask pick,Mask live){
        Mask full=next.on[x]|pick;
        for(Mask it=full;it;it&=it-1){
            int a=first(it);
            if(next.on[a]&full&through[x][a])return false;
        }
        next.count+=pop(pick);
        next.on[x]=full;
        next.free[x]=0;
        for(Mask it=live;it;it&=it-1)next.free[first(it)]&=~(1U<<x);
        for(Mask it=pick;it;it&=it-1)next.on[first(it)]|=1U<<x;
        for(Mask it=full;it;it&=it-1){
            int a=first(it);
            next.free[a]&=~(full&through[x][a]);
        }
        return true;
    }

    bool walk(State s,Mask live){
        ++nodes;
        Deg cur,lo,hi;
        for(int i=0;i<N;++i){
            cur[i]=pop(s.on[i]);
            lo[i]=max(floor[i],cur[i]);
            hi[i]=min(ceil[i],cur[i]+pop(s.free[i]));
            if(lo[i]>hi[i])return false;
        }
        for(int i=0;i<N;++i)for(int j=0;j<i;++j){
            int bound=pairbound[i][j]+int((s.on[i]>>j)&1);
            if(hi[i]+hi[j]<bound)return false;
            lo[i]=max(lo[i],bound-hi[j]);
            lo[j]=max(lo[j],bound-hi[i]);
            if(hi[i]+hi[j]==pairbound[i][j]){
                s.free[i]&=~(1U<<j);
                s.free[j]&=~(1U<<i);
            }
        }
        int low=0,high=0;
        for(int i=0;i<N;++i){
            hi[i]=min(hi[i],cur[i]+pop(s.free[i]));
            if(lo[i]>hi[i])return false;
            low+=lo[i];high+=hi[i];
        }
        if(low>2*goal||high<2*goal)return false;
        if(!live){
            if(s.count!=goal)return false;
            ++leaves;result=s.on;return true;
        }
        Mask saturated=0;
        for(Mask it=live;it;it&=it-1){
            int i=first(it),oldlo=lo[i];
            lo[i]=max(lo[i],2*goal-high+hi[i]);
            hi[i]=min(hi[i],2*goal-low+oldlo);
            if(lo[i]>hi[i])return false;
            if(lo[i]==cur[i]+pop(s.free[i]))saturated|=1U<<i;
        }
        int rank=numeric_limits<int>::max(),row=-1,min_extra=0,max_extra=0;
        Mask required=0,optional=0;
        for(Mask it=live;it;it&=it-1){
            int i=first(it);Mask force=s.free[i]&saturated;
            int a=pop(force),b=pop(s.free[i])-a;
            int from=max(0,lo[i]-cur[i]-a),to=min(b,hi[i]-cur[i]-a);
            if(from>to)return false;
            int ways=0;for(int j=from;j<=to;++j)ways+=choose[b][j];
            if(ways<rank){rank=ways;row=i;min_extra=from;max_extra=to;
                required=force;optional=s.free[i]&~force;}
        }
        Mask rem=live^(1U<<row);
        for(Mask sel=optional;;sel=(sel-1)&optional){
            int t=pop(sel);
            if(min_extra<=t && t<=max_extra){
                State child=s;
                if(set_row(child,row,required|sel,rem)&&walk(child,rem))return true;
            }
            if(!sel)break;
        }
        return false;
    }

    bool run(istream&in){
        in>>edges>>goal>>ex18>>ex17;
        State base;
        for(int i=0;i<N;++i)base.free[i]=ALL^(1U<<i);
        for(int k=0;k<edges;++k){
            array<int,3> t;in>>t[0]>>t[1]>>t[2];
            for(int i=0;i<3;++i){
                int a=t[i],b=t[(i+1)%3],c=t[(i+2)%3];
                through[a][b]|=1U<<c;through[b][a]|=1U<<c;++olddeg[a];
            }
        }
        int q;in>>q;
        for(int k=0;k<q;++k){
            int a,b,val;in>>a>>b>>val;
            if(val){base.on[a]|=1U<<b;base.on[b]|=1U<<a;++base.count;}
            base.free[a]&=~(1U<<b);base.free[b]&=~(1U<<a);
        }
        for(int a=0;a<N;++a)for(int b=0;b<a;++b){
            if(base.on[a]&base.on[b]&through[a][b]){
                if(base.on[a]>>b&1)return false;
                base.free[a]&=~(1U<<b);base.free[b]&=~(1U<<a);
            }
            pairbound[a][b]=pairbound[b][a]=edges+goal-ex17-olddeg[a]-olddeg[b]+pop(through[a][b]);
        }
        for(int M=(2*goal+N-1)/N;M<N;++M){
            auto before=nodes;
            for(int v=0;v<N;++v){
                for(int i=0;i<N;++i){
                    floor[i]=max(0,edges+goal-ex18-olddeg[i]);
                    ceil[i]=M-(i<v);
                }
                floor[v]=M;
                if(walk(base,ALL))return true;
            }
            cout<<"max_degree "<<M<<" nodes "<<nodes-before<<"\n"<<flush;
        }
        return false;
    }
};

int main(int argc,char**argv){
    if(argc!=2)return 2;
    ifstream in(argv[1]);if(!in)return 2;
    for(int i=0;i<=N;++i){
        choose[i][0]=choose[i][i]=1;
        for(int j=1;j<i;++j)choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
    }
    Engine e;bool ok=e.run(in);if(!in)return 3;
    cout<<(ok?"SAT":"UNSAT")<<" nodes "<<e.nodes<<"\n";
    if(ok){for(auto v:e.result)cout<<v<<" ";cout<<"\n";}
}
