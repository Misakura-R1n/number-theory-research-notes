#define WALK404_GRAPH_ONLY
#include "walk404.cpp"
#include <numeric>
using Quad=std::array<int,4>;
std::vector<Quad> quartets;
int shared[L][L];
struct Clause{Triple face{};int n=0;};
struct Trades{
    const Graph& g;int n,which;std::ostream& out;
    std::vector<int> missing;
    std::array<std::vector<Clause>,L> old{};
    std::array<int,4> add{},rem{};
    std::array<bool,L> added{},removed{};
    unsigned low=0;
    long long tries=0,edits=0;
    std::unordered_set<uint64_t> unique;
    void hit(const std::vector<Clause>& clauses,int used){
        int sel=-1,mind=99;
        for(size_t i=0;i<clauses.size();i++){
            const auto& c=clauses[i];bool seen=false;
            for(int j=0;j<c.n;j++)if(removed[c.face[j]]){seen=true;break;}
            if(!seen&&c.n<mind){mind=c.n;sel=int(i);if(mind==1)break;}
        }
        if(sel<0){
            if(used!=n){
                if constexpr(N==18)return; // Any further removal would have a valid strict supergraph.
                throw std::runtime_error("higher than the 405 maximum");
            }
            auto order=rem;std::sort(order.begin(),order.begin()+n);uint64_t key=0;
            for(int j=0;j<n;j++)key=(key<<10)+order[j];if(!unique.insert(key).second)return;
            auto d=g.degree; // g.degree is a C array, so copy the values explicitly below.
            int degrees[N];std::copy(d,d+N,degrees);
            for(int j=0;j<n;j++){for(int x:face[add[j]])degrees[x]++;for(int x:face[rem[j]])degrees[x]--;}
            if(*std::min_element(degrees,degrees+N)<MINIMUM)return;
            if constexpr(N==18){
                Graph trial=g;for(int j=0;j<n;j++){trial.change(rem[j],-1);trial.change(add[j],1);}
                for(int j=0;j<L;j++)if(!trial.has(j)&&!trial.blockers(j))return;
            }
            out<<which;for(int j=0;j<n;j++)out<<" "<<add[j];for(int j=0;j<n;j++)out<<" "<<order[j];out<<"\n";edits++;return;
        }
        if(used==n)return;
        // A maximal family of disjoint unsatisfied clauses gives a lower bound on new removals.
        if(n-used<=2){
            std::array<int,12> touched{};int cnt=0,packing=0;
            for(const auto& c:clauses){
                bool meets=false;for(int j=0;j<c.n;j++)if(removed[c.face[j]]||std::find(touched.begin(),touched.begin()+cnt,c.face[j])!=touched.begin()+cnt){meets=true;break;}
                if(!meets){if(++packing>n-used)return;for(int j=0;j<c.n;j++)touched[cnt++]=c.face[j];}
            }
        }
        const auto& c=clauses[sel];
        for(int k=0;k<c.n;k++){int f=c.face[k];removed[f]=true;rem[used]=f;hit(clauses,used+1);removed[f]=false;}
    }
    void candidate(){
        unsigned covered=0;for(int j=0;j<n;j++)for(int x:face[add[j]])covered|=1u<<x;
        if(low&~covered)return;
        tries++;std::vector<Clause> clauses;clauses.reserve(n*n+n*n);
        for(int j=0;j<n;j++)clauses.insert(clauses.end(),old[add[j]].begin(),old[add[j]].end());
        int found[6],count=0;
        for(int j=0;j<n;j++)for(int k=j+1;k<n;k++){
            int q=shared[add[j]][add[k]];if(q<0||std::find(found,found+count,q)!=found+count)continue;
            found[count++]=q;Clause c;bool valid=true;
            for(int f:quartets[q])if(g.has(f))c.face[c.n++]=f;else if(!added[f])valid=false;
            if(valid){if(c.n==0)return;clauses.push_back(c);}
        }
        unique.clear();hit(clauses,0);
    }
    void choose(int depth,size_t start){
        if(depth==n){candidate();return;}
        for(size_t i=start;i+size_t(n-depth)<=missing.size();i++){
            int f=missing[i];added[f]=true;add[depth]=f;choose(depth+1,i+1);added[f]=false;
        }
    }
    void run(){
        low=g.lows();if(std::popcount(low)>3*n)return;
        for(int f=0;f<L;f++)if(!g.has(f)){
            unsigned m=g.blockers(f);if(!m)throw std::runtime_error("nonmaximal seed");if(std::popcount(m)>n)continue;
            auto [a,b,c]=face[f];
            for(;m;m&=m-1){int z=std::countr_zero(m);old[f].push_back({{id[a][b][z],id[a][c][z],id[b][c][z]},3});}
            missing.push_back(f);
        }
        choose(0,0);
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;const int n=std::stoi(argv[1]),lo=std::stoi(argv[4]),hi=std::stoi(argv[5]);if(n<1||n>4)return 2;
    std::ifstream in(argv[2]);std::ofstream out(argv[3]);int j=0;
    for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){face[j]={a,b,c};Triple p=face[j];do{id[p[0]][p[1]][p[2]]=j;}while(std::next_permutation(p.begin(),p.end()));j++;}
    for(auto& row:shared)std::fill(row,row+L,-1);
    for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++){
        Quad q{id[a][b][c],id[a][b][d],id[a][c][d],id[b][c][d]};int qid=quartets.size();quartets.push_back(q);
        for(int f:q)for(int h:q)shared[f][h]=qid;
    }
    std::string raw;int i=0;long long tries=0,edits=0;
    while(in>>raw){if(i>=hi)break;if(i>=lo){
        Graph g=parse(raw);Trades test{g,n,i,out};test.run();tries+=test.tries;edits+=test.edits;
    }i++;}
    std::cout<<"arity "<<n<<" start "<<lo<<" end "<<i<<" tested additions "<<tries<<" labelled repairs "<<edits<<"\n";
}
