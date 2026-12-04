#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
struct Triple {unsigned char p[3];};
struct Row {int a,b;};
int main(int argc,char** argv){
    if(argc!=3)return 2;std::ifstream in(argv[1]);std::ofstream out(argv[2]);
    if(!in||!out)return 2;
    std::vector<Row> pairs;int ids[14][14]{};
    for(int i=0;i<14;++i)for(int j=i+1;j<14;++j){ids[i][j]=pairs.size();pairs.push_back({i,j});}
    std::vector<Triple> triples;
    for(int i=0;i<14;++i)for(int j=i+1;j<14;++j)for(int k=j+1;k<14;++k)
        triples.push_back({{(unsigned char)ids[i][j],(unsigned char)ids[i][k],(unsigned char)ids[j][k]}});
    long long total=0,pass0=0,pass1=0;
    std::string mask;
    while(in>>mask){
        ++total;int c[91]{},ne=0,pp=0;
        int occupied[365];
        for(auto it=mask.rbegin();it!=mask.rend();++it,pp+=4){
            unsigned nib=*it<='9'?*it-'0':*it-'a'+10;
            for(;nib;nib&=nib-1){
                int bit=pp+std::countr_zero(nib);occupied[ne++]=bit;
                for(int p:triples[bit].p)++c[p];
            }
        }
        int room=262-ne,remain[14],cap[91];
        std::fill(remain,remain+14,8);
        bool ok=true;
        for(int p=0;p<91;p++){
            cap[p]=std::min(4,10-c[p]);
            if(cap[p]<0)ok=false;
            int low=std::max(0,6-c[p]);
            remain[pairs[p].a]-=low;remain[pairs[p].b]-=low;room-=low;
        }
        if(!ok||room<0||*std::min_element(remain,remain+14)<0)continue;
        ++pass0;
        int best=0;
        // Greedy integral dual for the positive triangle-cover inequalities.
        int d[365]{},lists[5][365]{},cnt[5]{};
        for(int j=0;j<ne;++j){
            int t=occupied[j];auto p=triples[t].p;
            d[t]=cap[p[0]]+cap[p[1]]+cap[p[2]]-8;
            if(d[t]>0)lists[d[t]][cnt[d[t]]++]=t;
        }
        for(int rev=0;rev<2 && best<=room;rev++){
            bool used[91]{};int lb=0;
            for(int w=4;w;--w)for(int j=0;j<cnt[w];j++){
                auto p=triples[lists[w][rev?cnt[w]-j-1:j]].p;
                if(used[p[0]]||used[p[1]]||used[p[2]])continue;
                lb+=w;
                for(int i=0;i<3;i++)used[p[i]]=true;
            }
            best=std::max(best,lb);
        }
        if(best>room)continue;
        ++pass1;out<<mask<<" "<<room<<" "<<best<<"\n";
    }
    std::cout<<"total "<<total<<" simple "<<pass0<<" packing "<<pass1<<"\n";
}
