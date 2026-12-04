// Search all additions to finite clique-free cores, for arbitrary small n,r.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using Word=unsigned;
struct Atom {Word v;std::array<int,6> edge;};
struct Blue {int gain,atom;};
struct Run {
    int n,r,t,ex,need,cap;
    std::vector<Word> edges;std::vector<Atom> q;
    std::vector<char> red;std::vector<int> singles;std::vector<Word> last;
    std::vector<std::vector<int>> witnesses;
    std::vector<int> allblue,chosen;std::vector<Blue> blue;
    std::string representation;
    std::uint64_t lines=0,cores=0,raw_possible=0,petal_possible=0,additions=0,exact=0;
    std::uint64_t one_up=0,passed_deletions=0;

    static void sets(int n,int k,int at,Word b,std::vector<Word>& dest) {
        if(!k){dest.push_back(b);return;}
        for(int i=at;i+k<=n;++i)sets(n,k-1,i+1,b|(1U<<i),dest);
    }
    Run(int n,int r,int t,int e,int c):n(n),r(r),t(t),ex(e),need(e-t+1),cap(c) {
        std::vector<int> lookup(1<<n,-1);
        sets(n,r,0,0,edges);
        for(size_t i=0;i<edges.size();++i)lookup[edges[i]]=i;
        std::vector<Word> blocks;sets(n,r+1,0,0,blocks);
        for(Word v:blocks) {
            Atom a{};a.v=v;int j=0;
            for(Word b=v;b;b&=b-1)a.edge[j++]=lookup[v^(b&-b)];
            q.push_back(a);
        }
        red.resize(edges.size());singles.resize(edges.size());last.resize(edges.size());
        witnesses.resize(edges.size());
    }
    bool pack(const std::vector<Word>& avail,int req) {
        if(!req)return true;
        for(int i=0;i+req<=(int)avail.size();++i) {
            std::vector<Word> rest;
            for(int j=i+1;j<(int)avail.size();++j)
                if(std::popcount(avail[i]&avail[j])<r)rest.push_back(avail[j]);
            if(pack(rest,req-1))return true;
        }
        return false;
    }
    bool final() {
        ++additions;std::vector<Word> u;
        for(auto& a:q){
            bool good=true;for(int j=0;j<=r;++j)if(!red[a.edge[j]]){good=false;break;}
            if(good){u.push_back(a.v);if((int)u.size()>cap)return false;}
        }
        ++exact;if(pack(u,t+1))return false;
        std::string file="candidate-"+std::to_string(n)+"-"+std::to_string(r)+"-"+std::to_string(t)+".json";
        std::ofstream out(file);
        out<<"{\"n\":"<<n<<",\"r\":"<<r<<",\"t\":"<<t<<",\"comparison_ex\":"<<ex
           <<",\"core\":\""<<representation<<"\",\"cliques\":"<<u.size()<<",\"added_vertex_masks\":[";
        for(size_t i=0;i<chosen.size();++i){if(i)out<<',';out<<q[chosen[i]].v;}
        out<<"]}\n";return true;
    }
    bool extend(int from,int left,int gain) {
        if(!left)return final();
        for(int i=from;i+left<=(int)blue.size();++i) {
            int cost=gain;for(int j=i;j<i+left;++j)cost+=blue[j].gain;
            if(cost>cap)break;
            auto& a=q[blue[i].atom];bool ok=true;
            for(int j=0;j<=r;++j)if(red[a.edge[j]]){ok=false;break;}
            if(!ok)continue;
            chosen.push_back(blue[i].atom);for(int j=0;j<=r;++j)red[a.edge[j]]=1;
            if(extend(i+1,left-1,gain+blue[i].gain))return true;
            for(int j=0;j<=r;++j)red[a.edge[j]]=0;chosen.pop_back();
        }
        return false;
    }
    int parse(const std::string& s) {
        int count=0,idx=0;
        std::fill(red.begin(),red.end(),0);
        for(auto it=s.rbegin();it!=s.rend();++it) {
            char c=*it;
            int v=(c>='0'&&c<='9')?c-'0':(c>='a'&&c<='f')?c-'a'+10:-1;
            if(v<0)std::abort();
            count+=std::popcount((unsigned)v);
            for(int j=0;j<4;++j,++idx)if(v&(1<<j)){
                if(idx>=(int)red.size())std::abort();red[idx]=1;
            }
        }
        return count;
    }
    bool check(const std::string& s) {
        ++lines;
        if(parse(s)!=need)return false;
        ++cores;allblue.clear();std::fill(singles.begin(),singles.end(),0);
        for(size_t i=0;i<q.size();++i) {
            auto& a=q[i];int seen=0,hole=-1;
            for(int j=0;j<=r;++j){int x=a.edge[j];if(red[x])++seen;else hole=x;}
            if(seen==r+1)std::abort();
            if(seen==0)allblue.push_back(i);
            if(seen==r){++singles[hole];last[hole]=a.v;}
        }
        if((int)allblue.size()<t)return false;
        ++raw_possible;blue.clear();
        for(int i:allblue){
            auto& a=q[i];int total=0,faces=0;Word common=0;bool same=true;
            for(int j=0;j<=r;++j){
                int e=a.edge[j];if(!singles[e])continue;
                total+=singles[e];++faces;Word x=last[e]&~a.v;
                if(singles[e]>1||(common&&common!=x))same=false;
                common=x;
            }
            // Two single-hole witnesses on different faces and with different
            // outside points can replace the candidate clique, adding one to
            // the matching no matter which other blue cliques are selected.
            if(faces>1&&!same)continue;
            blue.push_back({total+1,i});
        }
        if((int)blue.size()<t)return false;
        ++petal_possible;representation=s;
        std::sort(blue.begin(),blue.end(),[](auto a,auto b){return a.gain<b.gain;});
        return extend(0,t,0);
    }
    bool allowed_after(int qi,int remove,int& w1,int& w2) const {
        int first_face=-1,first_w=-1,second_w=-1;
        Word first_out=0,rem=remove<0?0:edges[remove];
        for(int j=0;j<=r;++j){
            int e=q[qi].edge[j];
            for(int w:witnesses[e]){
                if(rem&&(q[w].v&rem)==rem)continue;
                Word x=q[w].v&~q[qi].v;
                if(first_face<0){first_face=j;first_w=w;first_out=x;}
                else if(first_face==j){second_w=w;}
                else if(x!=first_out){w1=first_w;w2=w;return false;}
                else if(second_w>=0){w1=second_w;w2=w;return false;}
            }
        }
        return true;
    }
    bool deletions(const std::string& s) {
        if(parse(s)!=need+1)return false;
        ++one_up;for(auto& w:witnesses)w.clear();
        std::vector<int> bs;std::vector<std::pair<int,int>> near;
        for(size_t i=0;i<q.size();++i){
            int cnt=0,z=-1,yes=-1;
            for(int j=0;j<=r;++j){int e=q[i].edge[j];if(red[e]){++cnt;yes=e;}else z=e;}
            if(cnt==r+1)std::abort();
            if(cnt==r)witnesses[z].push_back(i);
            if(cnt==1)near.push_back({i,yes});
            if(!cnt)bs.push_back(i);
        }
        std::vector<unsigned short> extra(edges.size(),0);
        int every=0,w1=-1,w2=-1;
        for(int b:bs) {
            if(allowed_after(b,-1,w1,w2)){++every;continue;}
            // Only removal of a red face of one of these two witnesses can
            // remedy their incompatible outside vertices.
            int candidates[12],nc=0;
            for(int w:{w1,w2})for(int j=0;j<=r;++j){
                int e=q[w].edge[j];
                if(red[e]&&std::find(candidates,candidates+nc,e)==candidates+nc)candidates[nc++]=e;
            }
            for(int j=0;j<nc;++j)if(allowed_after(b,candidates[j],w1,w2))++extra[candidates[j]];
        }
        // A newly all-blue clique contains the removed edge, hence no two
        // such new cliques can be in the same packing.
        std::vector<char> near_ok(edges.size(),0);
        for(auto [b,e]:near)if(!near_ok[e]&&allowed_after(b,e,w1,w2))near_ok[e]=1;
        std::vector<int> candidates;
        for(int e=0;e<(int)edges.size();++e)
            if(red[e]&&every+extra[e]+near_ok[e]>=t)candidates.push_back(e);
        static constexpr char hex[]="0123456789abcdef";
        for(int e:candidates){
            ++passed_deletions;
            std::string child=s;
            char& c=child[child.size()-1-e/4];
            int old=c<='9'?c-'0':c-'a'+10;
            c=hex[old^(1<<(e%4))];
            if(check(child))return true;
        }
        return false;
    }
    void report() {
        std::cout<<"{\"lines\":"<<lines<<",\"cores\":"<<cores<<",\"blue_enough\":"<<raw_possible
                 <<",\"private_witness_test\":"<<petal_possible<<",\"additions\":"<<additions
                 <<",\"packing_tests\":"<<exact<<",\"one_up_parents\":"<<one_up
                 <<",\"preselected_children\":"<<passed_deletions<<"}"<<std::endl;
    }
};
int main(int argc,char**argv) {
    if(argc<7)return 2;
    int n=std::atoi(argv[2]),r=std::atoi(argv[3]),t=std::atoi(argv[4]);
    if(n<r+1||n>20||r>5||r<2||t<1)return 2;
    Run a(n,r,t,std::atoi(argv[5]),std::atoi(argv[6]));
    std::ifstream f(argv[1]);if(!f)return 2;
    bool del=argc>7&&std::string(argv[7])=="deletions";
    std::uint64_t stop=argc>7&&!del?std::stoull(argv[7]):~std::uint64_t(0),inputs=0;
    std::string s;
    while(inputs<stop&&std::getline(f,s)) {
        if(!s.empty()&&s.back()=='\r')s.pop_back();if(s.empty())continue;
        ++inputs;if(del?a.deletions(s):a.check(s)){a.report();return 1;}
        if(inputs%2000000==0)a.report();
    }
    a.report();
}
