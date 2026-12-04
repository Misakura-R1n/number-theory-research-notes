#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
struct UF{
    int p[14];UF(){for(int i=0;i<14;i++)p[i]=i;}
    int find(int i){while(i!=p[i])i=p[i]=p[p[i]];return i;}
    void same(int i,int j){p[find(i)]=find(j);}
};
struct Triple {int a,b,c;};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[2]);
    if(!in||!out)return 2;
    std::vector<Triple> triples;
    for(int i=0;i<14;++i)for(int j=i+1;j<14;++j)for(int k=j+1;k<14;++k)triples.push_back({i,j,k});
    long long all=0,codes=0,sums=0,colors=0,splits=0;
    std::string h;
    while(in>>h){
        ++all;unsigned char codeg[14][14]{},deg[14]{};
        std::vector<Triple> es;es.reserve(221);
        int tpos=0;
        for(auto it=h.rbegin();it!=h.rend();++it,tpos+=4){
            unsigned v=*it<='9'?*it-'0':*it-'a'+10;
            for(;v;v&=v-1){
                auto t=triples[tpos+std::countr_zero(v)];es.push_back(t);
                ++deg[t.a];++deg[t.b];++deg[t.c];++codeg[t.a][t.b];++codeg[t.a][t.c];++codeg[t.b][t.c];
            }
        }
        if(es.size()<218 || es.size()>220)return 3;
        bool ok=true;UF uf;
        for(int i=0;i<14;++i)for(int j=i+1;j<14;++j){
            int c=codeg[i][j];if(c<5||c>10)ok=false;
            if(c==5)uf.same(i,j);
        }
        if(!ok)continue;
        ++codes;
        for(auto t:es){
            int sum=codeg[t.a][t.b]+codeg[t.a][t.c]+codeg[t.b][t.c];
            if(sum<19){ok=false;break;}
            if(sum<21){uf.same(t.a,t.b);uf.same(t.a,t.c);}
        }
        if(!ok)continue;
        ++sums;
        std::vector<int> cs;
        for(int i=0;i<14;++i)if(uf.find(i)==i)cs.push_back(i);
        std::vector<unsigned> cbit(cs.size());
        for(int i=0;i<14;++i){
            auto p=std::find(cs.begin(),cs.end(),uf.find(i))-cs.begin();
            cbit[p]|=1U<<i;
        }
        std::vector<unsigned> possible;
        for(int bit=0;bit<(1<<cs.size());++bit){
            unsigned red=0;for(int k=0;k<int(cs.size());++k)if((bit>>k)&1)red|=cbit[k];
            int r=std::popcount(red);
            if(r!=6 && r!=7)continue;
            if(r==7 && (red&1))continue;
            int removed=(r==6?219:220)-int(es.size());
            if(removed<0||removed>3)continue;
            bool good=true;
            for(int i=0;i<14 && good;++i){
                int different=(red>>i&1)?r-5:9-r;
                int t=int(deg[i])-45+different;
                if(t<0 || t>6 || (removed && t==6))good=false;
                for(int j=i+1;j<14;++j)
                    if(codeg[i][j]==10 && !(((red>>i)^(red>>j))&1))good=false;
            }
            if(good)possible.push_back(red);
        }
        if(!possible.empty()){
            ++colors;splits+=possible.size();
            out<<h;for(auto x:possible)out<<" "<<x;out<<"\n";
        }
    }
    std::cout<<"total="<<all<<" pair="<<codes<<" triple="<<sums<<" colored_cores="<<colors<<" colorings="<<splits<<"\n";
}
