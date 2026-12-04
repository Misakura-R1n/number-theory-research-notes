// Second checker: use the earlier fixed-neighborhood enumerator, with the
// actual parent degrees and codegrees supplied by the new input.
#include <limits>
#define EXTENSION_LIBRARY
#include "../../erdos500-19/fixed-extremal-18/pivot88.cpp"
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::ifstream in(argv[1]);if(!in)return 2;
    for(int i=0;i<=N;++i){ways[i][0]=ways[i][i]=1;
        for(int j=1;j<i;++j)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];}
    Search s;int ec;in>>ec>>s.target;
    if(ec!=485||s.target!=89)return 2;
    Deg d{};
    for(int k=0;k<ec;++k){int i,j,h;in>>i>>j>>h;
        ++d[i];++d[j];++d[h];
        for(auto t:{std::array<int,3>{i,j,h},{j,h,i},{h,i,j}}){
            s.through[t[0]][t[1]]|=1U<<t[2];s.through[t[1]][t[0]]|=1U<<t[2];
            ++s.cg[t[0]][t[1]];++s.cg[t[1]][t[0]];
        }
    }
    int nr;in>>nr;
    for(int i=0;i<nr;++i){int v,g;in>>v>>g;std::vector<Deg> gens(g);
        for(auto& perm:gens)for(auto& point:perm)in>>point;
        s.pivotgens.push_back({v,gens});}
    if(!in)return 2;
    for(int i=0;i<N;++i){s.minimum[i]=574-486-d[i];
        for(int j=0;j<N;++j)s.bounds[i][j]=574-405-d[i]-d[j]+s.cg[i][j];}
    s.maxnodes=std::numeric_limits<long long>::max();
    bool ok=s.allpivots(10,17,false);
    std::cout<<(ok?"SAT":s.stopped?"UNKNOWN":"UNSAT")<<" "<<s.classes<<" "<<s.nodes<<"\n";
    return ok||s.stopped?1:0;
}
