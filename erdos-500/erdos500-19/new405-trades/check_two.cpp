#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using F=std::array<int,3>;
int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[2]);
    std::vector<F> faces;int id[17][17][17]{};
    for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)for(int k=j+1;k<17;k++){id[i][j][k]=int(faces.size());faces.push_back({i,j,k});}
    std::vector<std::array<int,4>> four;
    for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)for(int k=j+1;k<17;k++)for(int l=k+1;l<17;l++)
        four.push_back({id[i][j][k],id[i][j][l],id[i][k][l],id[j][k][l]});
    int seed=0,models=0;std::string s;
    while(in>>s){
        std::array<bool,680> live{};std::array<int,17> degree{};std::vector<int> old;
        for(int k=0;k<680;k++){
            int j=int(s.size())-1-k/4;int v=j<0?0:(s[j]<='9'?s[j]-'0':s[j]-'a'+10);
            if(!(v>>(k%4)&1))continue;live[k]=true;old.push_back(k);for(int x:faces[k])degree[x]++;
        }
        std::array<std::vector<F>,680> groups;
        // A quartet missing exactly one face is broken by removing one of its three old faces.
        std::map<std::pair<int,int>,std::pair<int,int>> together;
        for(auto q:four){
            std::vector<int> yes,no;for(int h:q)(live[h]?yes:no).push_back(h);
            if(no.empty())return 3;
            if(no.size()==1)groups[no[0]].push_back({yes[0],yes[1],yes[2]});
            if(no.size()==2)together[{no[0],no[1]}]={yes[0],yes[1]};
        }
        std::array<std::vector<int>,680> singles;
        std::map<std::pair<int,int>,std::vector<int>> duals;
        for(int j=0;j<680;j++)if(!live[j]){
            auto& g=groups[j];if(g.empty())return 4;
            if(g.size()==1)for(int a:g[0])singles[a].push_back(j);
            if(g.size()==2)for(int a:g[0])for(int b:g[1])duals[std::minmax(a,b)].push_back(j);
        }
        std::vector<int> helpful;for(int h:old)if(!singles[h].empty())helpful.push_back(h);
        std::set<std::pair<int,int>> candidate;
        for(int h:helpful)for(int l:(singles[h].size()>=2?old:helpful))if(h!=l)candidate.insert(std::minmax(h,l));
        for(auto const& [p,vs]:duals)candidate.insert(p);
        for(auto [h,l]:candidate){
            std::vector<int> usable=singles[h];usable.insert(usable.end(),singles[l].begin(),singles[l].end());
            auto it=duals.find({h,l});if(it!=duals.end())usable.insert(usable.end(),it->second.begin(),it->second.end());
            std::sort(usable.begin(),usable.end());usable.erase(std::unique(usable.begin(),usable.end()),usable.end());
            for(size_t j=0;j<usable.size();j++)for(size_t k=j+1;k<usable.size();k++){
                int a=usable[j],b=usable[k];
                auto f=together.find({a,b});
                if(f!=together.end() && h!=f->second.first&&h!=f->second.second&&l!=f->second.first&&l!=f->second.second)continue;
                auto d=degree;for(int x:faces[a])d[x]++;for(int x:faces[b])d[x]++;for(int x:faces[h])d[x]--;for(int x:faces[l])d[x]--;
                if(*std::min_element(d.begin(),d.end())<71)continue;
                out<<seed<<" "<<a<<" "<<b<<" "<<h<<" "<<l<<"\n";models++;
            }
        }
        seed++;
    }
    std::cout<<"seeds "<<seed<<" labelled two trades "<<models<<"\n";
}
