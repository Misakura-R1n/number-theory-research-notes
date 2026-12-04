#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using mask_t=std::uint64_t;
struct Search {
    int goal,weights[7]{},tri[7][7][7]{},pair_id[5][5]{};
    int arcs[7][7]{},sinks[7]{};
    int local_id[7][7]{},link_bit[7][7][7]{},witness[7]{};
    std::vector<std::array<int,3>> triples;
    // Independent-subset feasibility for all 2^15 possible link graphs on 6 vertices.
    std::array<std::array<int,64>,7> gain{},global_mask{};
    std::array<std::vector<std::array<unsigned char,64>>,7> best;
    mask_t best_edges=0;
    long long cores=0,graphs=0,rowsearch=0;
    explicit Search(const std::array<int,7>& parts,int threshold):goal(threshold) {
        std::copy(parts.begin(),parts.end(),weights);
        int p=0;
        for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)pair_id[i][j]=pair_id[j][i]=p++;
        for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k) {
            int id=triples.size();
            tri[i][j][k]=tri[i][k][j]=tri[j][k][i]=tri[j][i][k]=tri[k][i][j]=tri[k][j][i]=id;
            triples.push_back({i,j,k});
        }
        for(int i=0;i<7;++i) {
            int u=0;
            for(int j=0;j<7;++j)if(i!=j)local_id[i][j]=u++;
            int k=0;
            for(int j=0;j<7;++j)if(j!=i)for(int h=j+1;h<7;++h)if(h!=i)
                link_bit[i][j][h]=link_bit[i][h][j]=1<<k++;
            int x=weights[i]/3,y=(weights[i]+1)/3,z=(weights[i]+2)/3;
            sinks[i]=x*y*z+x*(x-1)*y/2+y*(y-1)*z/2+z*(z-1)*x/2;
            gain[i][0]=sinks[i];
            for(int j=0;j<7;++j)arcs[i][j]=weights[i]*(weights[i]-1)*weights[j]/2;
            for(int m=1;m<64;++m)for(int j=0;j<7;++j)if(j!=i && (m>>local_id[i][j]&1)) {
                gain[i][m]+=arcs[i][j];global_mask[i][m]|=1<<j;
            }
        }
        for(auto& table:best)table.resize(32768);
        for(int l=0;l<32768;++l)for(int m=0;m<64;++m) {
            int k=0;bool ok=true;
            for(int i=0;i<6;++i)for(int j=i+1;j<6;++j,++k)
                if((l>>k&1) && (m>>i&1) && (m>>j&1))ok=false;
            for(int i=0;i<7;++i) {
                if(weights[i]==1)continue;
                int ans=ok?m:0;
                for(int bits=m;bits;bits&=bits-1) {
                    int sub=best[i][l][m^(bits&-bits)];
                    if(gain[i][sub]>gain[i][ans])ans=sub;
                }
                best[i][l][m]=ans;
            }
        }
    }
    bool solve(const int* link,std::array<int,7> available,int need) {
        ++rowsearch;
        int choice[7]{},selected[7]{},sum=0;
        for(int i=0;i<7;++i) {
            choice[i]=best[i][link[i]][available[i]];
            selected[i]=global_mask[i][choice[i]];sum+=gain[i][choice[i]];
        }
        if(sum<need)return false;
        int u=-1,v=-1,loss=-1;
        for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)
            if((selected[i]>>j&1) && (selected[j]>>i&1)) {
                int x=best[i][link[i]][available[i]^(1<<local_id[i][j])];
                int y=best[j][link[j]][available[j]^(1<<local_id[j][i])];
                int delta=std::min(gain[i][choice[i]]-gain[i][x],gain[j][choice[j]]-gain[j][y]);
                if(sum-delta<need)return false;
                if(delta>loss){u=i;v=j;loss=delta;}
            }
        if(u<0){std::copy(selected,selected+7,witness);return true;}
        auto second=available;
        available[u]^=1<<local_id[u][v];second[v]^=1<<local_id[v][u];
        return solve(link,available,need) || solve(link,second,need);
    }
    bool run() {
        std::vector<std::array<int,3>> internal;
        for(auto t:triples)if(t[2]<5)internal.push_back(t);
        int core_cost[1024]{},link_cost[2][1024]{},both_cost[32]{};
        for(int m=0;m<1024;++m) {
            for(int j=0;j<10;++j)if(m>>j&1) {
                auto [a,b,c]=internal[j];core_cost[m]+=weights[a]*weights[b]*weights[c];
            }
            for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)if(m>>pair_id[i][j]&1)
                for(int h=0;h<2;++h)link_cost[h][m]+=weights[5+h]*weights[i]*weights[j];
        }
        for(int m=0;m<32;++m)for(int i=0;i<5;++i)if(m>>i&1)
            both_cost[m]+=weights[5]*weights[6]*weights[i];
        std::array<bool,1024> seen{};
        int max_other=0;for(int i=0;i<7;++i){max_other+=sinks[i];for(int j=i+1;j<7;++j)max_other+=std::max(arcs[i][j],arcs[j][i]);}
        std::array<int,7> avail;avail.fill(63);
        for(int core=0;core<1024;++core) {
            if(seen[core])continue;
            std::array<int,5> perm{0,1,2,3,4};
            do {
                bool preserves=true;for(int j=0;j<5;++j)if(weights[j]!=weights[perm[j]])preserves=false;
                if(!preserves)continue;
                int label=0;
                for(int j=0;j<10;++j)if(core>>j&1) {
                    auto t=internal[j];for(int&v:t)v=perm[v];std::sort(t.begin(),t.end());
                    label|=1<<int(std::find(internal.begin(),internal.end(),t)-internal.begin());
                }
                seen[label]=true;
            } while(std::next_permutation(perm.begin(),perm.end()));
            bool ok=true;
            int base[7]{};mask_t core_edges=0;
            auto add=[&](int* link,mask_t& bits,int a,int b,int c){
                bits|=mask_t(1)<<tri[a][b][c];link[a]|=link_bit[a][b][c];link[b]|=link_bit[b][a][c];link[c]|=link_bit[c][a][b];
            };
            for(int j=0;j<10;++j)if(core>>j&1) {
                auto [a,b,c]=internal[j];add(base,core_edges,a,b,c);
            }
            for(int omit=0;omit<5;++omit) {
                int cnt=0;for(int j=0;j<10;++j)if(core>>j&1 && std::find(internal[j].begin(),internal[j].end(),omit)==internal[j].end())++cnt;
                if(cnt==4)ok=false;
            }
            if(!ok)continue;
            ++cores;
            std::vector<int> links;
            for(int m=0;m<1024;++m) {
                bool good=true;
                for(int j=0;j<10;++j)if(core>>j&1){
                    auto [a,b,c]=internal[j];
                    int forbid=(1<<pair_id[a][b])|(1<<pair_id[b][c])|(1<<pair_id[a][c]);
                    if((m&forbid)==forbid){good=false;break;}
                }
                if(good)links.push_back(m);
            }
            for(int x:links)for(int y:links) {
                if(weights[5]==weights[6] && x>y)continue;
                int pref=core_cost[core]+link_cost[0][x]+link_cost[1][y];
                if(pref+both_cost[31]+max_other<goal)continue;
                int base2[7];std::copy(base,base+7,base2);mask_t edges=core_edges;
                for(int i=0;i<5;++i)for(int j=i+1;j<5;++j){
                    int k=1<<pair_id[i][j];if(x&k)add(base2,edges,i,j,5);if(y&k)add(base2,edges,i,j,6);
                }
                for(int m=0;m<32;++m) {
                    int score=pref+both_cost[m];
                    if(score+max_other<goal)continue;
                    bool good=true;for(int i=0;i<5;++i)if(m>>i&1)for(int j=i+1;j<5;++j)
                        if((m>>j&1) && ((x&y)>>pair_id[i][j]&1))good=false;
                    if(!good)continue;
                    ++graphs;
                    int link[7];std::copy(base2,base2+7,link);mask_t all=edges;
                    for(int i=0;i<5;++i)if(m>>i&1)add(link,all,i,5,6);
                    if(solve(link,avail,goal-score)){best_edges=all;return true;}
                }
            }
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=10)return 1;
    std::array<int,7> w;
    for(int i=0;i<7;++i){w[i]=std::stoi(argv[i+1]);if(w[i]<1)return 2;}
    int t=std::stoi(argv[8]);Search s(w,t);bool found=s.run();
    std::ofstream f(argv[9]);for(int i:w)f<<i<<" ";
    f<<t<<" "<<found<<" "<<s.cores<<" "<<s.graphs<<" "<<s.rowsearch<<" "<<s.best_edges;
    for(int i:s.witness)f<<" "<<i;
    f<<"\n";std::cout<<"goal="<<t<<" found="<<found<<" cores="<<s.cores<<" graphs="<<s.graphs<<" nodes="<<s.rowsearch<<"\n";
}
