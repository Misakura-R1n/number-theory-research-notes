#define main base_walk_main
#include "../trade_walk.cpp"
#undef main
#include <sstream>
#include <set>

struct Plateau484{
    Sampler m;std::array<int,18> deg{};int open=0;std::mt19937_64 random;
    Plateau484(std::string const& mask,uint64_t seed):m(18,seed),random(seed){
        for(size_t i=0;i<m.triples.size();i++)if(i/4<mask.size()){
            char c=mask[mask.size()-1-i/4];int z=c<='9'?c-'0':c-'a'+10;
            if(z>>(i%4)&1){m.flip(i);for(int x:m.triples[i])deg[x]++;}
        }
        m.start=m.present;m.distance=0;m.verify();
        if(m.m!=486||m.tetra)throw std::runtime_error("invalid extremal parent");
    }
    int local(int t){
        int n=!m.present[t]&&m.score[t]==0;
        for(auto const& row:m.other_faces[t])for(int k:row)n+=!m.present[k]&&m.score[k]==0;
        return n;
    }
    void flip(int t){
        int prev=local(t),d=m.present[t]?-1:1;m.flip(t);
        open+=local(t)-prev;for(int x:m.triples[t])deg[x]+=d;
    }
    bool can_remove(int add,int rem)const{
        const auto& f=m.triples[add];for(int x:m.triples[rem])if(deg[x]<=80&&std::find(f.begin(),f.end(),x)==f.end())return false;
        return true;
    }
    void start(){
        std::vector<int> live;
        for(size_t i=0;i<m.present.size();i++)if(m.present[i])live.push_back(i);
        int a=live[random()%live.size()],b=-1;
        while(b<0){int test=live[random()%live.size()];bool disjoint=true;
            for(int x:m.triples[a])for(int y:m.triples[test])if(x==y)disjoint=false;
            if(disjoint)b=test;
        }
        flip(a);flip(b);
        if(open<2||*std::min_element(deg.begin(),deg.end())<80)throw std::runtime_error("invalid start deletion");
    }
    bool jump(int step,int& previousAdd,int& previousDel){
        std::vector<std::pair<int,int>> active;
        for(int a=0;a<(int)m.present.size();a++)if(!m.present[a]&&m.score[a]<=1){
            if(!m.score[a]){
                for(int k=0;k<22;k++){
                    int h=random()%m.present.size();
                    if(m.present[h]&&can_remove(a,h)&&!(h==previousAdd&&a==previousDel))active.emplace_back(a,h);
                }
            }else for(auto q:m.other_faces[a])if(m.present[q[0]]&&m.present[q[1]]&&m.present[q[2]]){
                for(int h:q)if(can_remove(a,h)&&!(h==previousAdd&&a==previousDel))active.emplace_back(a,h);
                break;
            }
        }
        if(active.empty())return false;
        int n=std::min(16,int(active.size())),best=-100000,which=0;bool noisy=random()%7==0;
        for(int k=0;k<n;k++){
            int j=k+random()%(active.size()-k);std::swap(active[k],active[j]);auto [a,h]=active[k];
            flip(h);flip(a);
            int dist=(m.distance-2)/2;
            int score=-6*open+std::min(15,dist)+int(random()%(noisy?18:5))-(m.tabu[a]>step?6:0)-(m.tabu[h]>step?6:0);
            flip(a);flip(h);
            if(score>best){best=score;which=k;}
        }
        auto [a,h]=active[which];flip(h);flip(a);m.tabu[a]=m.tabu[h]=step+8;
        previousAdd=a;previousDel=h;
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    std::ifstream seeds(argv[1]);std::ofstream out(argv[2]);int paths=std::stoi(argv[3]),steps=std::stoi(argv[4]);uint64_t seed=std::stoull(argv[5]);
    std::string raw;std::set<std::string> found;long long states=0,maximal=0;int i=0,reach=0;
    while(seeds>>raw){
        for(int path=0;path<paths;path++){
            Plateau484 g(raw,seed+(++i)*2904549243ULL);g.start();int a=-1,h=-1;
            for(int z=0;z<steps;z++){
                states++;int d=(g.m.distance-2)/2;reach=std::max(reach,d);
                if(!g.open&&d>=3){
                    maximal++;
                    std::stringstream ss;g.m.write(ss);std::string word=ss.str();
                    if(found.insert(word).second){
                        g.m.verify();if(g.m.m!=484||g.m.tetra||*std::min_element(g.deg.begin(),g.deg.end())<80)throw std::runtime_error("bad candidate");
                        out<<(i-1)/paths<<" "<<path<<" "<<z<<" "<<d<<" "<<word<<"\n";
                    }
                }
                if(!g.jump(z,a,h))break;
            }
        }
    }
    std::cout<<"states "<<states<<" farthest new triples "<<reach<<" maximal visits "<<maximal<<" labelled candidates "<<found.size()<<"\n";
}
