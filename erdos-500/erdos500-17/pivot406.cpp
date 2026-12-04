#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <fstream>
#include <iostream>
#include <string>

// Set one old point's neighborhood, then branch on individual undecided pairs.
// Every pruning rule uses exact degree capacities or a forbidden old triple.
constexpr int N=16;
int target=71;
constexpr unsigned all=(1U<<N)-1;
int pop(unsigned x){return std::popcount(x);}
int first(unsigned x){return std::countr_zero(x);}
using Rows=std::array<unsigned,N>;
struct State { Rows yes{},can{};int count=0; };
struct Search{
    unsigned through[N][N]{};
    std::array<int,N> original{},minimum{};
    int pivot=0,oldsize=0;
    long long neighborhoods=0,pass=0,nodes=0;
    Rows result{};

    explicit Search(const std::string& hex){
        int k=0;
        for(int a=0;a<N;++a)for(int b=a+1;b<N;++b)for(int c=b+1;c<N;++c,++k){
            int j=int(hex.size())-1-k/4;
            if(j<0)continue;
            int h=hex[j]<='9'?hex[j]-'0':hex[j]-'a'+10;
            if(!(h>>(k%4)&1))continue;
            ++oldsize;++original[a];++original[b];++original[c];
            through[a][b]|=1U<<c;through[b][a]|=1U<<c;
            through[a][c]|=1U<<b;through[c][a]|=1U<<b;
            through[b][c]|=1U<<a;through[c][b]|=1U<<a;
        }
        for(int i=0;i<N;++i)minimum[i]=std::max(0,target-original[i]);
        pivot=int(std::max_element(minimum.begin(),minimum.end())-minimum.begin());
    }
    static void remove(State& s,int i,int j){s.can[i]&=~(1U<<j);s.can[j]&=~(1U<<i);}
    bool select(State& s,int i,int j)const{
        if(!(s.can[i]>>j&1U))return bool(s.yes[i]>>j&1U);
        remove(s,i,j);s.yes[i]|=1U<<j;s.yes[j]|=1U<<i;++s.count;
        unsigned forbid=through[i][j];
        if(forbid&s.yes[i]&s.yes[j])return false;
        for(unsigned it=forbid&s.yes[i]&s.can[j];it;it&=it-1)remove(s,j,first(it));
        for(unsigned it=forbid&s.yes[j]&s.can[i];it;it&=it-1)remove(s,i,first(it));
        return true;
    }
    bool finish(State s){
        ++nodes;
        int lower[N]{},cap[N]{};
        for(;;){
            int total=0,required=0,tight=-1;
            if(s.count>target)return false;
            for(int i=0;i<N;++i){
                cap[i]=pop(s.can[i]);total+=cap[i];
                lower[i]=std::max(0,minimum[i]-pop(s.yes[i]));
                if(lower[i]>cap[i])return false;
                required+=lower[i];
                if(cap[i] && cap[i]==lower[i])tight=i;
            }
            if(total<2*(target-s.count)||required>2*(target-s.count))return false;
            if(s.count==target){result=s.yes;return true;}
            if(tight<0)break;
            for(unsigned it=s.can[tight];it;it&=it-1)
                if(!select(s,tight,first(it)))return false;
        }
        int bi=-1,bj=-1,best=-10000;
        for(int i=0;i<N;++i)for(unsigned it=s.can[i]&~((1U<<(i+1))-1);it;it&=it-1){
            int j=first(it);
            int tighten=24-std::min(cap[i]-lower[i],cap[j]-lower[j]);
            int blocks=pop(through[i][j]&((s.yes[i]&s.can[j])|(s.yes[j]&s.can[i])));
            int weight=3*blocks+tighten;
            if(weight>best){best=weight;bi=i;bj=j;}
        }
        if(bi<0)return false;
        State without=s;remove(without,bi,bj);
        if(finish(without))return true;
        return select(s,bi,bj)&&finish(s);
    }
    bool run(){
        const unsigned domain=all^(1U<<pivot);
        for(unsigned S=domain;;S=(S-1)&domain){
            int size=pop(S);
            if(size>=minimum[pivot]){
                ++neighborhoods;
                State s;
                s.yes[pivot]=S;s.count=size;
                bool viable=true;
                for(int i=0;i<N;++i){
                    if(i==pivot)continue;
                    s.can[i]=domain^(1U<<i);
                    if(S>>i&1U){
                        s.yes[i]=1U<<pivot;
                        s.can[i]&=~(S&through[pivot][i]);
                    }
                    if(pop(s.can[i])+pop(s.yes[i])<minimum[i]){viable=false;break;}
                }
                if(viable){
                    ++pass;
                    if(finish(s))return true;
                }
            }
            if(!S)break;
        }
        return false;
    }
};

int main(int argc,char**argv){
    if(argc!=3 && argc!=4)return 2;
    if(argc==4)target=std::stoi(argv[3]);
    std::ifstream inp(argv[1]);std::ofstream out(argv[2]);
    if(!inp||!out)return 2;
    int count=0;long long nbs=0,passes=0,nn=0;
    auto t=std::chrono::steady_clock::now();
    std::string mask;
    while(inp>>mask){
        Search s(mask);
        if(s.oldsize!=335)return 2;
        bool found=s.run();
        ++count;nbs+=s.neighborhoods;passes+=s.pass;nn+=s.nodes;
        out<<mask<<" "<<s.pivot<<" "<<s.minimum[s.pivot]<<" "<<s.neighborhoods<<" "<<s.pass<<" "<<s.nodes<<" "<<found<<"\n";
        if(found){std::cout<<"WITNESS "<<mask;for(unsigned row:s.result)std::cout<<" "<<row;std::cout<<"\n";return 0;}
    }
    std::cout<<"COMPLETE parents="<<count<<" neighborhoods="<<nbs<<" pass="<<passes<<" binary_nodes="<<nn
        <<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<std::endl;
}
