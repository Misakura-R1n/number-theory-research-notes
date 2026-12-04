#include <iostream>
#include <fstream>
#include <bit>
#include <vector>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
struct Triple {int a,b,c,vertices;};

bool feasible(const std::vector<std::array<int,4>>& rows,int extra[91],int cap){
    bool any=false;
    int bestval=0;std::array<int,4> best{};
    for(const auto& row:rows){
        auto [a,b,c,r]=row;
        int miss=r-extra[a]-extra[b]-extra[c];
        if(miss>cap)return false;
        if(miss>bestval){bestval=miss;best=row;any=true;}
    }
    if(!any)return true;
    if(cap<=0)return false;
    for(int j=0;j<3;++j){
        int i=best[j];++extra[i];
        bool ok=feasible(rows,extra,cap-1);
        --extra[i];if(ok)return true;
    }
    return false;
}

int transversal(const unsigned short* sets,int count,unsigned short seen,int limit){
    int first=0;
    while(first<count && (sets[first]&seen)!=0)++first;
    if(first==count) return std::popcount(seen);
    if(!limit) return 7;
    int best=7;
    unsigned r=sets[first];
    while(r){
        unsigned b=r & -r;r-=b;
        int result=transversal(sets+first,count-first,static_cast<unsigned short>(seen|b),limit-1);
        if(result<best)best=result;
    }
    return best;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::ifstream in(argv[1]);if(!in)return 2;
    int pi[14][14]{},pc=0;unsigned short pairv[91];
    for(int i=0;i<14;++i)for(int j=i+1;j<14;++j){
        pi[i][j]=pc;pairv[pc++]=(1<<i)|(1<<j);
    }
    std::vector<Triple> tt;
    for(int i=0;i<14;++i)for(int j=i+1;j<14;++j)for(int k=j+1;k<14;++k)
        tt.push_back({pi[i][j],pi[i][k],pi[j][k],(1<<i)|(1<<j)|(1<<k)});
    std::ofstream cases17("severity-17-upto3.txt"),cases18("severity-18-upto4.txt");
    std::string h;int cr[6]{}, m17=0,m16=0;int mh[3][32]{};
    int exact17[7]{},exact18[7]{};
    int negative[24]{},negative17[24]{};long long rows=0;
    while(in>>h){
        uint8_t deg[91]{};int ids[364],ne=0;
        std::size_t p=0;
        for(auto it=h.rbegin();it!=h.rend();++it,p+=4){
            unsigned q=*it<='9'?*it-'0':*it-'a'+10;
            while(q){
                int t=p+std::countr_zero(q);q&=q-1;
                ids[ne++]=t;auto [a,b,c,v]=tt[t];++deg[a];++deg[b];++deg[c];
            }
        }
        if(ne<218||ne>220)return 3;
        unsigned short sets[455]{};int n=0;
        int mn=*std::min_element(deg,deg+91);
        int low[91],cost=0;
        for(int i=0;i<91;++i){
            low[i]=std::max(0,5-int(deg[i]));cost+=low[i];
            if(low[i])sets[n++]=pairv[i];
        }
        int mintri=100;
        for(int k=0;k<ne;++k){
            auto [a,b,c,v]=tt[ids[k]];auto val=deg[a]+deg[b]+deg[c];mintri=std::min(mintri,val);
            if(val<=18){sets[n++]=v;
                int gap=19-val-low[a]-low[b]-low[c];
                if(gap>0){
                    // An auxiliary, independent packing bound is computed below.
                }
            }
        }
        if(mn>=5 && mintri>=18)++m17;
        if(mn>=6 && mintri>=20)++m16;
        if(mn>=5)++mh[ne-218][mintri];
        // A greedy packing of residual pair costs on disjoint triangle pair-sets.
        int order[20][364],sizes[20]{};
        for(int k=0;k<ne;++k){
            auto [a,b,c,v]=tt[ids[k]];
            int gap=19-deg[a]-deg[b]-deg[c]-low[a]-low[b]-low[c];
            if(gap>0)order[gap][sizes[gap]++]=ids[k];
        }
        bool used[91]{};
        for(int j=19;j>=1;--j)for(int k=0;k<sizes[j];++k){
            auto [a,b,c,v]=tt[order[j][k]];if(!used[a]&&!used[b]&&!used[c]){
                used[a]=used[b]=used[c]=true;cost+=j;
            }
        }
        ++negative[std::min(23,cost)];
        int cost17=0;
        for(int i=0;i<91;++i)cost17+=low[i];
        std::fill(used,used+91,false);
        for(int j=19;j>=2;--j)for(int k=0;k<sizes[j];++k){
            auto [a,b,c,v]=tt[order[j][k]];if(!used[a]&&!used[b]&&!used[c]){
                used[a]=used[b]=used[c]=true;cost17+=j-1;
            }
        }
        ++negative17[std::min(23,cost17)];
        for(int mode=0;mode<2;++mode){
            int floor=mode?cost:cost17;
            auto out=mode?exact18:exact17;
            if(floor>5){++out[6];continue;}
            std::vector<std::array<int,4>> cs;
            for(int j=19;j>=1;--j)for(int k=0;k<sizes[j];++k){
                int rhs=j-(mode?0:1);
                if(rhs>0){
                    auto [a,b,c,v]=tt[order[j][k]];
                    cs.push_back({a,b,c,rhs});
                }
            }
            int base=0;for(int i=0;i<91;++i)base+=low[i];
            int slack[91]{};
            int n=floor;while(n<=5&&!feasible(cs,slack,n-base))++n;
            ++out[n];
            if(mode==0&&n<=3)cases17<<n<<" "<<h<<"\n";
            if(mode==1&&n<=4)cases18<<n<<" "<<h<<"\n";
        }
        int cv=transversal(sets,n,0,3);++cr[std::min(4,cv)];++rows;
    }
    std::cout<<"rows "<<rows<<" T<=3:";for(int i=0;i<5;++i)std::cout<<" "<<cr[i];std::cout<<"\n";
    std::cout<<"17-405 local feasible min>=8: "<<m17<<" 16-334 stronger control: "<<m16<<"\n";
    for(int e=0;e<3;e++){std::cout<<218+e;for(int i=0;i<32;i++)if(mh[e][i])std::cout<<" "<<i<<":"<<mh[e][i];std::cout<<"\n";}
    for(int q=0;q<2;++q){
        std::cout<<"exact "<<17+q<<":";
        for(int i=0;i<=6;++i)std::cout<<" "<<(q?exact18:exact17)[i];
        std::cout<<"\n";
    }
    std::cout<<"17-point bounds:";for(int i=0;i<24;i++)if(negative17[i])std::cout<<" "<<i<<":"<<negative17[i];std::cout<<"\n";
    std::cout<<"pair-deficit lower bounds:";for(int i=0;i<24;i++)if(negative[i])std::cout<<" "<<i<<":"<<negative[i];std::cout<<"\n";
}
