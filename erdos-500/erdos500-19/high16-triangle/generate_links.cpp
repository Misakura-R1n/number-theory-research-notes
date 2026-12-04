#include "seed16.hpp"
#include <filesystem>
#include <cstdio>
#include <chrono>
extern "C" void links(int n,int target,const int* mins,const unsigned* triangles,void(*accept)(const unsigned*));
std::ofstream* stream;
uint64_t count=0;
void save_link(const unsigned* rows){
    std::array<uint8_t,15> bits{};int pos=0;
    for(int i=0;i<16;i++)for(int j=i+1;j<16;j++,pos++)if(rows[i]>>j&1)bits[pos/8]|=1u<<(pos%8);
    stream->write(reinterpret_cast<char*>(bits.data()),bits.size());++count;
}
int main(int argc,char**argv){
    if(argc<4)return 2;int q=std::stoi(argv[1]),lo=std::stoi(argv[2]),hi=std::stoi(argv[3]);
    std::ifstream input("../../erdos500-17/level-16.txt");std::vector<Triple> ts;
    for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int z=j+1;z<16;z++)ts.push_back({i,j,z});
    std::string s;int id=-1;std::string root="links"+std::to_string(q);std::filesystem::create_directories(root);
    while(input>>s){
        ++id;if(id<lo)continue;if(id>=hi)break;char nm[12];std::snprintf(nm,sizeof(nm),"%04d",id);
        auto name=root+"/"+nm+".bin";if(std::filesystem::exists(name))continue;
        auto t=std::chrono::steady_clock::now();Seed G=parse(s,ts);std::array<int,16> mins{};
        std::array<unsigned,256> arr;for(int i=0;i<16;i++){mins[i]=q-G.degree[i];for(int j=0;j<16;j++)arr[16*i+j]=G.links[i][j];}
        std::ofstream out(name+".tmp",std::ios::binary);if(!out) return 4;stream=&out;count=0;
        links(16,q,mins.data(),arr.data(),save_link);out.close();std::filesystem::rename(name+".tmp",name);
        std::cout<<id<<" "<<q<<" "<<count<<" "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<std::endl;
    }
}
