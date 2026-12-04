#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

// Enumerate all improvements within a fixed number of deleted edges of the
// balanced cyclic Turan construction. All vertices and pairs may be changed.
using Triple = std::array<int,3>;
struct Quad {
    std::vector<int> standard, absent;
};
struct Hit { int absent; unsigned fourth; };
struct State {
    std::array<unsigned, 360> unhit{};
};

struct Search {
    int n, budget, gain, anchor=-1;
    long long nodes=0, leaves=0, viable=0, node_limit;
    bool interrupted=false, found=false;
    std::array<int,17> part{}, color{};
    std::map<Triple,int> id;
    std::vector<Triple> triples;
    std::vector<int> old, missing, missing_index;
    std::vector<bool> deleted;
    std::vector<std::vector<Hit>> effects;
    std::vector<std::vector<std::pair<int,std::array<int,3>>>> obstacles;
    std::vector<Quad> quads;
    State initial;

    Search(int order,int radius,long long limit,int improvement):
            n(order),budget(radius),gain(improvement),node_limit(limit) {
        int widths[]={n/3,(n+1)/3,(n+2)/3};
        int v=0;
        for(int j=0;j<3;++j) for(int k=0;k<widths[j];++k) part[v++]=j;
        for(int a=0;a<n;++a) for(int b=a+1;b<n;++b) for(int c=b+1;c<n;++c) {
            Triple t{a,b,c};
            int i=triples.size();
            id[t]=i; triples.push_back(t);
            int counts[3]{};
            for(int u:t) ++counts[part[u]];
            bool present=counts[0] && counts[1] && counts[2];
            for(int j=0;j<3;++j) present|=(counts[j]==2 && counts[(j+1)%3]==1);
            missing_index.push_back(present ? -1 : int(missing.size()));
            if(present) old.push_back(i); else missing.push_back(i);
        }
        deleted.resize(triples.size());
        effects.resize(triples.size());
        obstacles.resize(missing.size());
        for(int a=0;a<n;++a) for(int b=a+1;b<n;++b) for(int c=b+1;c<n;++c) for(int d=c+1;d<n;++d) {
            std::array<int,4> qq{a,b,c,d};
            Quad q;
            for(int skip:qq) {
                Triple t{};int k=0;
                for(int i:qq) if(i!=skip) t[k++]=i;
                int ti=id[t];
                if(missing_index[ti]<0) q.standard.push_back(ti);
                else q.absent.push_back(missing_index[ti]);
            }
            if(q.absent.empty()) std::abort();
            if(q.absent.size()==1) {
                int mi=q.absent[0], witness=-1;
                auto tri=triples[missing[mi]];
                for(int i:qq) if(std::find(tri.begin(),tri.end(),i)==tri.end()) witness=i;
                if (witness<0) std::abort();
                initial.unhit[mi]|=1U<<witness;
                // Store the three possible deletion edges by their anchor pair.
                std::array<int,3> alternatives{};
                for(int k=0;k<3;++k) {
                    Triple removed{tri[(k+1)%3],tri[(k+2)%3],witness};
                    std::sort(removed.begin(),removed.end());
                    alternatives[k]=id[removed];
                    effects[alternatives[k]].push_back({mi,1U<<witness});
                }
                obstacles[mi].push_back({witness,alternatives});
            }
            quads.push_back(q);
        }
    }

    void drop(State& s,int t) const {
        for(Hit h:effects[t]) s.unhit[h.absent]&=~h.fourth;
    }

    bool select_added(std::vector<bool>& in,int count) {
        if(count<budget+gain) return false;
        for(const Quad& q:quads) {
            if(std::any_of(q.standard.begin(),q.standard.end(),[&](int t){return deleted[t];})) continue;
            if(!std::all_of(q.absent.begin(),q.absent.end(),[&](int i){return in[i];})) continue;
            // At least one of the newly added triples in this tetrahedron
            // has to be removed. The distinguished anchor is always retained.
            for(int i:q.absent) if(i!=anchor) {
                in[i]=false;
                if(select_added(in,count-1)) return true;
                in[i]=true;
            }
            return false;
        }
        return true;
    }

    void walk(const State& s,int left,unsigned used,int after) {
        if(found || interrupted) return;
        if(++nodes>node_limit) {interrupted=true;return;}
        int possible=0;
        for(int i=0;i<int(missing.size());++i) possible+=std::popcount(s.unhit[i])<=left;
        if(possible<budget+gain) return;
        if(left==0) {
            ++leaves;
            std::vector<bool> add(missing.size(),false);
            for(int i=0;i<int(missing.size());++i) add[i]=s.unhit[i]==0;
            if(select_added(add,possible)) {
                found=true;
                std::cout<<"WITNESS missing standard ids";
                for(int i:old) if(deleted[i]) std::cout<<" "<<i;
                std::cout<<" added ids";
                for(int i=0;i<int(missing.size());++i) if(add[i]) std::cout<<" "<<missing[i];
                std::cout<<std::endl;
            }
            return;
        }
        ++viable;
        // Within each color, the unused vertices may still be permuted freely.
        // A triple's orbit is its multiset of colors and of individually fixed
        // vertices. Keep its least representative in the global triple order.
        std::set<Triple> keys;
        for(int t:old) {
            if(deleted[t]) continue;
            Triple key=triples[t];
            unsigned more=used;
            for(int& v:key) {
                more|=1U<<v;
                v=(used>>v&1U) ? 32+v : color[v];
            }
            std::sort(key.begin(),key.end());
            if(!keys.insert(key).second || t<=after) continue;
            deleted[t]=true;
            State next=s; drop(next,t);
            walk(next,left-1,more,t);
            deleted[t]=false;
            if(found || interrupted) return;
        }
    }

    void run() {
        std::set<Triple> classes;
        for(int i=0;i<int(missing.size());++i) {
            Triple signature=triples[missing[i]];
            for(int& a:signature) a=part[a];
            if(!classes.insert(signature).second) continue;
            anchor=i;
            auto& options=obstacles[i];
            int k=options.size();
            for(const auto& opt:options)
                if(part[opt.first]!=part[options[0].first]) std::abort();
            if(k>budget)continue;
            for(int a=0;a<=k;++a) for(int b=0;b<=k-a;++b) {
                State s=initial;
                color=part;
                for(int x=0;x<3;++x) color[triples[missing[i]][x]]=4+x;
                for(int j=0;j<k;++j) {
                    int type=j<a ? 0 : j<a+b ? 1 : 2;
                    int t=options[j].second[type];
                    color[options[j].first]=8+type;
                    deleted[t]=true;drop(s,t);
                }
                walk(s,budget-k,0,-1);
                for(const auto& option:options) for(int t:option.second) deleted[t]=false;
                if(found || interrupted) return;
            }
        }
    }
};

int main(int argc,char** argv) {
    if(argc!=4 && argc!=5)return 2;
    int n=std::stoi(argv[1]), radius=std::stoi(argv[2]);
    if(n<14||n>17||radius<0)return 2;
    int gain=argc==5 ? std::stoi(argv[4]) : 1;
    if(radius+gain<1)return 2;
    Search s(n,radius,std::stoll(argv[3]),gain);
    s.run();
    std::cout<<"n="<<n<<" radius="<<radius<<" gain="<<gain<<" standard="<<s.old.size()
             <<" nodes="<<s.nodes<<" possible_nonterminal="<<s.viable
             <<" possible_leaves="<<s.leaves<<" outcome="
             <<(s.found?"improvement":s.interrupted?"node_limit":"none")<<std::endl;
}
