// Stream the order-ten catalogue and exactly test all admissible additions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using Word=std::uint64_t;
struct Mask {
    Word lo=0,hi=0;
    int size() const { return std::popcount(lo)+std::popcount(hi); }
    bool intersects(Mask o) const {return ((lo&o.lo)|(hi&o.hi))!=0;}
    Mask operator|(Mask o) const {return {lo|o.lo,hi|o.hi};}
    Mask minus(Mask o) const {return {lo&~o.lo,hi&~o.hi};}
    void set(int i) {if(i<64)lo|=Word(1)<<i;else hi|=Word(1)<<(i-64);}
    int single() const {return lo?std::countr_zero(lo):64+std::countr_zero(hi);}
};
struct Candidate { int gain,q; };

struct Search {
    static constexpr int num=210;
    int t,need,cap;
    Mask qmask[num],missing[num],core;
    std::array<int,4> faces[num];
    int cnt=0; Candidate blue[num];
    std::uint64_t read=0,cores=0,eligible=0,additions=0,packtests=0;
    std::uint64_t parents72=0,preselected71=0;
    int minimum=1000;

    Search(int t0):t(t0),need(76-t0),cap(7*t0) {
        int index[10][10][10]{},e=0,q=0;
        for(int a=0;a<10;++a)for(int b=a+1;b<10;++b)for(int c=b+1;c<10;++c)index[a][b][c]=e++;
        for(int a=0;a<10;++a)for(int b=a+1;b<10;++b)for(int c=b+1;c<10;++c)
        for(int d=c+1;d<10;++d) {
            faces[q]={index[a][b][c],index[a][b][d],index[a][c][d],index[b][c][d]};
            for(int j:faces[q])qmask[q].set(j);
            ++q;
        }
    }

    bool pack(Word live,int k,const Word* allowed) const {
        if(k==0)return true;
        while(std::popcount(live)>=k) {
            int i=std::countr_zero(live);live&=live-1;
            if(pack(live&allowed[i],k-1,allowed))return true;
        }
        return false;
    }

    bool verify(Mask used) {
        ++additions;
        int ids[num],count=0;
        for(int q=0;q<num;++q)if(!missing[q].minus(used).size())ids[count++]=q;
        minimum=std::min(minimum,count);
        if(count>cap)return false;
        ++packtests;
        if(count>=64)std::abort();
        Word allowed[64]{};
        for(int i=0;i<count;++i)for(int j=0;j<i;++j)
            if(!qmask[ids[i]].intersects(qmask[ids[j]])) {
                allowed[i]|=Word(1)<<j;allowed[j]|=Word(1)<<i;
            }
        if(pack((Word(1)<<count)-1,t+1,allowed))return false;
        Mask H=core|used;
        char buf[256];
        std::snprintf(buf,sizeof(buf),
            "{\"n\":10,\"r\":3,\"t\":%d,\"edges\":%d,\"core\":\"%llx%016llx\",\"H\":\"%llx%016llx\",\"cliques\":%d}\n",
            t,H.size(),(unsigned long long)core.hi,(unsigned long long)core.lo,
            (unsigned long long)H.hi,(unsigned long long)H.lo,count);
        std::ofstream(std::string("candidate-10-3-")+std::to_string(t)+".json")<<buf;
        std::cout<<buf;return true;
    }

    bool add(int pos,int left,int gain,Mask used) {
        if(left==0)return verify(used);
        for(int i=pos;i+left<=cnt;++i) {
            int bound=gain;
            for(int j=i;j<i+left;++j)bound+=blue[j].gain;
            if(bound>cap)break;
            Mask m=qmask[blue[i].q];
            if(!used.intersects(m)&&add(i+1,left-1,gain+blue[i].gain,used|m))return true;
        }
        return false;
    }

    bool scan(Mask h) {
        ++read;if(h.size()!=need)return false;
        ++cores;core=h;int singles[120]{};cnt=0;
        for(int q=0;q<num;++q) {
            Mask m=qmask[q].minus(h);missing[q]=m;
            int k=m.size();
            if(k==0)std::abort();
            if(k==1)++singles[m.single()];
            else if(k==4)blue[cnt++]={0,q};
        }
        if(cnt<t)return false;
        for(int i=0;i<cnt;++i) {
            int g=1;
            for(int j:faces[blue[i].q])g+=singles[j];
            blue[i].gain=g;
        }
        std::sort(blue,blue+cnt,[](auto a,auto b){return a.gain<b.gain;});
        int floor=0;for(int i=0;i<t;++i)floor+=blue[i].gain;
        if(floor>cap)return false;
        ++eligible;return add(0,t,0,{});
    }
    bool scan_deletions(Mask h) {
        if(h.size()!=72)return false;
        ++parents72;
        int singles[120]{},lost[120]{};
        int nblue=0,almost=0,blueidx[num],nearq[num],near_owner[num],gain[num];
        for(int q=0;q<num;++q) {
            Mask m=qmask[q].minus(h);
            int k=m.size();
            if(k==0)std::abort();
            if(k==4)blueidx[nblue++]=q;
            if(k==3){near_owner[almost]=qmask[q].minus(m).single();nearq[almost++]=q;}
            if(k==1) {
                int only=m.single();++singles[only];
                for(int e:faces[q])if(e!=only)++lost[e];
            }
        }
        if(nblue<4)return false;
        for(int j=0;j<nblue;++j){
            int g=1;for(int e:faces[blueidx[j]])g+=singles[e];
            gain[j]=g;
        }
        std::sort(gain,gain+nblue);
        int four=gain[0]+gain[1]+gain[2]+gain[3];
        int five=nblue>=5?four+gain[4]:10000;
        bool tryedge[120]{};
        // If all five chosen blue cliques already exist, erasing e destroys
        // at most lost[e] distinct forced single-hole cliques in their lower bound.
        if(five<=42)for(int e=0;e<120;++e)if(five-lost[e]<=35)tryedge[e]=true;
        // Otherwise exactly one chosen clique is newly blue: every such
        // clique contains e, and two chosen cliques cannot both contain e.
        // Its re-addition restores e, so the single-hole bound of the old
        // parent applies directly to the resulting H.
        if(four<35)for(int i=0;i<almost;++i) {
            int g=1;for(int v:faces[nearq[i]])g+=singles[v];
            if(four+g<=35)tryedge[near_owner[i]]=true;
        }
        for(int e=0;e<120;++e)if(tryedge[e]) {
            Mask removed;removed.set(e);
            if(!h.intersects(removed))continue;
            ++preselected71;if(scan(h.minus(removed)))return true;
        }
        return false;
    }
    void report() const {
        std::cout<<"{\"lines\":"<<read<<",\"cores\":"<<cores<<",\"eligible_cores\":"<<eligible
                 <<",\"potential_additions\":"<<additions<<",\"exact_packing_tests\":"<<packtests
                 <<",\"min_cliques\":"<<(minimum==1000?-1:minimum)
                 <<",\"parents72\":"<<parents72<<",\"preselected71\":"<<preselected71<<"}"<<std::endl;
    }
};

int main(int argc,char** argv) {
    if(argc<3)return 2;
    Search s(std::atoi(argv[2]));
    std::ifstream file(argv[1]);if(!file)return 2;
    std::string line;bool sub=argc>3&&std::string(argv[3])=="deletions";if(sub&&s.t!=5)return 2;
    std::uint64_t lines=0,stop=(argc>3&&!sub)?std::stoull(argv[3]):~Word(0);
    while(lines<stop&&std::getline(file,line)) {
        if(!line.empty()&&line.back()=='\r')line.pop_back();
        if(line.empty())continue;
        Mask h;
        for(char c:line) {
            int v=c>='a'&&c<='f'?c-'a'+10 : c>='0'&&c<='9'? c-'0':-1;
            if(v<0)return 3;
            h.hi=(h.hi<<4)|(h.lo>>60); h.lo=(h.lo<<4)|v;
        }
        ++lines;
        if(sub?s.scan_deletions(h):s.scan(h)){s.report();return 1;}
        if(lines%1000000==0)s.report();
    }
    s.report();
}
