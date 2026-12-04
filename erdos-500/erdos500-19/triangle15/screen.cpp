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
    std::ofstream found[3];const char* names[]={"triangle-273.txt","triangle-272.txt","triangle-272-no273.txt"};
    for(int i=0;i<3;++i)found[i].open(names[i]);
    long long counts[3][12]{},histLo[3][16]{};int pi[15][15],u[105],v[105],m=0;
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
        if(ne<272||ne>273)continue;
        const int t=273-ne,linkSize=61+t;
        for(int kind=t;kind<=(t?2:0);++kind){
            const bool no273=(kind==2);++counts[kind][0];
            if(*std::max_element(c,c+105)>10)continue;
            ++counts[kind][1];
            if(no273&&(*std::min_element(deg,deg+15)<53||std::count(deg,deg+15,53)>3))continue;
            ++counts[kind][2];
            int cap[105],star[15]{},total=0;
            for(int i=0;i<105;++i){cap[i]=std::min(3,10-c[i]);total+=cap[i];star[u[i]]+=cap[i];star[v[i]]+=cap[i];}
            if(total<3*linkSize)continue;++counts[kind][3];
            int lsum=0,hsum=0;bool ok=true;
            for(int i=0;i<15;++i){
                int low=std::max(0,81-deg[i]-star[i]),high=std::min(3-t,deg[i]-51);
                if(no273)high=std::min(high,2*deg[i]-105);
                if(low>high){ok=false;break;}lsum+=low;hsum+=high;
            }
            if(!ok||lsum>30-3*t||hsum<30-3*t)continue;++counts[kind][4];
            if(no273){
                for(int j=0;j<455;++j)if(!present[j]){
                    auto e=ts[j];if(c[e.p]+c[e.q]+c[e.r]==30){ok=false;break;}
                }
            }
            if(!ok)continue;++counts[kind][5];
            // Missed unit capacities on old pairs. Each old edge can contribute to at most six selected link incidences.
            int budget=total-3*linkSize;bool used[105]{};int floor=0;
            for(int gap=3;gap>0;--gap)for(int ptr=0;ptr<ne;++ptr){
                auto e=ts[vals[ptr]];if(cap[e.p]+cap[e.q]+cap[e.r]-6!=gap)continue;
                if(!used[e.p]&&!used[e.q]&&!used[e.r]){used[e.p]=used[e.q]=used[e.r]=true;floor+=gap;}
            }
            if(floor>budget)continue;++counts[kind][6];found[kind]<<s<<"\n";
        }
    }
    for(int i=0;i<3;++i){std::cout<<names[i]<<":";for(int j=0;j<7;++j)std::cout<<" "<<counts[i][j];std::cout<<"\n";}
}
