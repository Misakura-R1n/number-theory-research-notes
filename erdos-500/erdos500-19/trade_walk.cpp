// Search at a fixed edge count. Each score counts tetrahedra formed by
// adding one edge, or destroyed by removing it if the edge is present.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

using Triple = std::array<int,3>;
using Quad = std::array<int,4>;

struct Sampler {
    int n, m=0, tetra=0, distance=0, max_distance=0;
    std::vector<Triple> triples;
    std::vector<std::vector<Triple>> other_faces;
    std::vector<Quad> quads;
    std::vector<int> score, tabu;
    std::vector<unsigned char> present, start;
    std::mt19937_64 rng;
    explicit Sampler(int order, uint64_t seed): n(order), rng(seed) {
        std::vector<int> id(n*n*n,-1);
        auto at=[&](int a,int b,int c)->int& {return id[(a*n+b)*n+c];};
        for(int a=0;a<n;++a) for(int b=a+1;b<n;++b) for(int c=b+1;c<n;++c) {
            at(a,b,c)=triples.size(); triples.push_back({a,b,c});
        }
        size_t count=triples.size();
        other_faces.resize(count); score.resize(count); tabu.resize(count);
        present.resize(count); start.resize(count);
        for(int a=0;a<n;++a) for(int b=a+1;b<n;++b)
        for(int c=b+1;c<n;++c) for(int d=c+1;d<n;++d) {
            Quad q{at(a,b,c),at(a,b,d),at(a,c,d),at(b,c,d)};
            quads.push_back(q);
            for(int j=0;j<4;++j) other_faces[q[j]].push_back({q[(j+1)%4],q[(j+2)%4],q[(j+3)%4]});
        }
    }
    void flip(int e) {
        int delta=present[e]?-1:1;
        tetra+=delta*score[e];
        m+=delta; present[e]^=1;
        distance+=present[e]!=start[e]?1:-1;
        for(auto [a,b,c]:other_faces[e]) {
            if(present[a] && present[b]) score[c]+=delta;
            if(present[b] && present[c]) score[a]+=delta;
            if(present[c] && present[a]) score[b]+=delta;
        }
    }
    void verify() const {
        int check=0,edges=0,dist=0;
        std::vector<int> scores(triples.size());
        for(auto q:quads) {
            int available=present[q[0]]+present[q[1]]+present[q[2]]+present[q[3]];
            if(available==4) ++check;
            for(auto t:q) if(available-present[t]==3) ++scores[t];
        }
        for(size_t i=0;i<triples.size();++i) {edges+=present[i];dist+=present[i]!=start[i];}
        if(check!=tetra || edges!=m || scores!=score || dist!=distance) throw std::runtime_error("score audit");
    }
    void write(std::ostream& out) const {
        static const char* digits="0123456789abcdef";
        for(int j=(triples.size()-1)/4;j>=0;--j) {
            unsigned value=0;
            for(int bit=0;bit<4 && 4*j+bit<(int)triples.size();++bit) value|=present[4*j+bit]<<bit;
            out<<digits[value];
        }
    }
    int choose(bool remove,int step,int noise) {
        int best=-10000000,selected=-1,ties=0;
        for(int t=0;t<(int)triples.size();++t) {
            if(bool(present[t])!=remove) continue;
            if(!remove && tetra==0 && score[t]==0)return t;
            int val=100*(remove?score[t]:-score[t]);
            if(tabu[t]>step) val-=145;
            if(noise) val+=rng()%(noise+1);
            if(val>best){best=val;selected=t;ties=1;}
            else if(val==best && (rng()%++ties)==0)selected=t;
        }
        return selected;
    }
    void run(const std::string& input,const std::string& output,int steps) {
        std::ifstream src(input);
        std::string hex;src>>hex;
        if(!src)throw std::runtime_error("seed absent");
        for(int i=0;i<(int)triples.size();++i) {
            if(i/4>=(int)hex.size())break;
            char ch=hex[hex.size()-1-i/4];
            unsigned x=ch<='9'?ch-'0':ch-'a'+10;
            if(x>>(i%4)&1)flip(i);
        }
        start=present; distance=0; verify();
        if(tetra)throw std::runtime_error("invalid seed");
        int original=m, legal=0, saved=0, last_saved=-1000, best_lower=0;
        std::ofstream out(output);
        if(!out)throw std::runtime_error("cannot create output");
        for(int s=1;s<=steps;++s) {
            int phase=s%300;
            int noise=phase<32?260:phase<100?125:25;
            int add=choose(false,s,noise);flip(add);tabu[add]=s+4+rng()%8;
            if(!tetra) {
                verify();if(m!=original+1)throw std::runtime_error("witness size");
                out<<"WITNESS "<<s<<" ";write(out);out<<std::endl;return;
            }
            int drop=choose(true,s,noise);flip(drop);tabu[drop]=s+5+rng()%12;
            max_distance=std::max(max_distance,distance);
            if(!tetra) {
                ++legal;best_lower=std::max(best_lower,distance);
                if(distance>=8 && s-last_saved>=50 && saved<80) {
                    verify();out<<"CENTER "<<s<<" "<<distance<<" ";write(out);out<<"\n";
                    last_saved=s;++saved;
                }
            }
            if(s%4096==0)verify();
        }
        verify();
        out<<"DONE "<<steps<<" "<<legal<<" "<<saved<<" "<<max_distance<<" "<<best_lower<<"\n";
    }
};
int main(int argc,char**argv) {
    if(argc!=6)return 2;
    try {Sampler(std::stoi(argv[1]),std::stoull(argv[2])).run(argv[3],argv[4],std::stoi(argv[5]));}
    catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}

