#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
using std::array;using std::vector;
struct Triple{int a,b,c;int p,q,r;};
int main(int argc,char**argv){
    if(argc!=2)return 2;std::ifstream table(argv[1]);if(!table)return 2;
    std::ofstream found("patterns-272.txt");
    long long total=0,good=0,part=0,sums=0,bounds=0,extensions=0;int pi[15][15],u[105],v[105],m=0;
    for(int i=0;i<15;++i)for(int j=i+1;j<15;++j){u[m]=i;v[m]=j;pi[i][j]=m++;}
    vector<Triple> ts;
    for(int i=0;i<15;++i)for(int j=i+1;j<15;++j)for(int k=j+1;k<15;++k)ts.push_back({i,j,k,pi[i][j],pi[i][k],pi[j][k]});
    std::string s;
    while(table>>s){
        int deg[15]{},c[105]{},vals[455],ne=0;
        bool present[455]{};size_t p=0;
        for(auto it=s.rbegin();it!=s.rend();++it,p+=4){
            unsigned x=*it<='9'?*it-'0':*it-'a'+10;
            while(x){int bit=p+std::countr_zero(x);x&=x-1;vals[ne++]=bit;present[bit]=true;auto t=ts[bit];
                ++deg[t.a];++deg[t.b];++deg[t.c];++c[t.p];++c[t.q];++c[t.r];}
        }
        if(ne!=272)return 3;
        ++total;bool feasible=false;
        auto try_pattern=[&](int a,int b,int h,bool triple){
            ++part;int p[15];std::fill(p,p+15,2);p[a]=triple?1:0;p[b]=1;if(triple)p[h]=1;
            int target[15]{},star[15]{},cap[105]{},sum=0;
            for(int i=0;i<15;++i){
                target[i]=81-deg[i]-p[i];
                if(p[i]>deg[i]-51)return;
            }
            for(int z=0;z<105;++z){
                cap[z]=std::min(10-c[z],p[u[z]]+p[v[z]]>3?2:3);
                sum+=cap[z];star[u[z]]+=cap[z];star[v[z]]+=cap[z];
            }
            if(sum<186)return;
            for(int i=0;i<15;++i)if(star[i]<target[i])return;
            ++sums;
            int lo[105]{},hi[105];std::copy(cap,cap+105,hi);
            bool changed=true;
            while(changed){
                changed=false;int ls[15]{},hs[15]{};
                for(int z=0;z<105;++z){ls[u[z]]+=lo[z];ls[v[z]]+=lo[z];hs[u[z]]+=hi[z];hs[v[z]]+=hi[z];}
                for(int i=0;i<15;++i)if(ls[i]>target[i]||hs[i]<target[i])return;
                for(int z=0;z<105;++z){
                    int l=std::max({lo[z],target[u[z]]-hs[u[z]]+hi[z],target[v[z]]-hs[v[z]]+hi[z]});
                    int r=std::min({hi[z],target[u[z]]-ls[u[z]]+lo[z],target[v[z]]-ls[v[z]]+lo[z]});
                    if(l>r)return;if(l!=lo[z]||r!=hi[z]){lo[z]=l;hi[z]=r;changed=true;}
                }
                for(int ptr=0;ptr<ne;++ptr){
                    auto e=ts[vals[ptr]];int triple[3]={e.p,e.q,e.r};
                    int used=lo[e.p]+lo[e.q]+lo[e.r];if(used>6)return;
                    for(int z:triple){int high=std::min(hi[z],6-used+lo[z]);if(high<hi[z]){hi[z]=high;changed=true;}}
                }
            }
            ++bounds;
            int budget=0;for(int z=0;z<105;++z)budget+=hi[z];budget-=186;
            int spent=0;bool used[105]{};
            for(int gap=3;gap>0;--gap)for(int ptr=0;ptr<ne;++ptr){
                auto e=ts[vals[ptr]];if(hi[e.p]+hi[e.q]+hi[e.r]-6!=gap)continue;
                if(!used[e.p]&&!used[e.q]&&!used[e.r]){used[e.p]=used[e.q]=used[e.r]=true;spent+=gap;}
            }
            if(spent>budget)return;feasible=true;++extensions;
            found<<s<<" "<<a<<" "<<b<<" "<<(triple?h:-1)<<"\n";
        };
        for(int a=0;a<15;++a)for(int b=0;b<15;++b)if(a!=b){
            try_pattern(a,b,-1,false);
            if(b>a)for(int h=b+1;h<15;++h)try_pattern(a,b,h,true);
        }
        good+=feasible;
    }
    std::cout<<"cores "<<total<<" patterns "<<part<<" after star "<<sums<<" after propagation "<<bounds<<" final patterns "<<extensions<<" final cores "<<good<<"\n";
}
