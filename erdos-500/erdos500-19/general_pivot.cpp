// Reuse the exhaustively tested maximum-degree row search. Bounds here allow
// arbitrary 18-vertex parents, using the 18- and 17-vertex extremal numbers.
#define EXTENSION_LIBRARY
#include "fixed-extremal-18/pivot88.cpp"

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    std::ifstream input(argv[1]);
    int m, desired = std::stoi(argv[2]);
    if (!(input >> m)) return 2;
    Search search;
    search.target = desired - m;
    search.maxnodes = std::stoll(argv[3]);
    Deg degree{};
    for (int k=0; k<m; ++k) {
        int a,b,c; input >> a >> b >> c;
        if (!input || a<0 || a>=b || b>=c || c>=N) return 2;
        if (search.through[a][b] & (1U<<c)) return 2;
        ++degree[a]; ++degree[b]; ++degree[c];
        for (auto t : {std::array{a,b,c},std::array{b,c,a},std::array{c,a,b}}) {
            search.through[t[0]][t[1]] |= 1U<<t[2];
            search.through[t[1]][t[0]] |= 1U<<t[2];
            ++search.cg[t[0]][t[1]]; ++search.cg[t[1]][t[0]];
        }
    }
    for (int i=0; i<N; ++i) {
        search.minimum[i]=desired-486-degree[i];
        for (int j=0; j<N; ++j)
            search.bounds[i][j]=desired-405-degree[i]-degree[j]+search.cg[i][j];
    }
    int k; input >> k;
    for (int i=0; i<k; ++i) {
        int v,ng; input >> v >> ng;
        std::vector<Deg> gen(ng);
        for (auto& perm : gen) for (auto& x : perm) input >> x;
        if (!input || v<0 || v>=N || ng<0) return 2;
        search.pivotgens.push_back({v,gen});
    }
    for (int i=0;i<=N;++i) {
        ways[i][0]=ways[i][i]=1;
        for(int j=1;j<i;++j) ways[i][j]=ways[i-1][j-1]+ways[i-1][j];
    }
    bool sat=search.allpivots((2*search.target+N-1)/N,N-1,false);
    std::cout << (sat?"SAT":search.stopped?"UNKNOWN":"UNSAT") << " "
              << search.classes << " " << search.nodes << "\n";
    if (sat) { for (auto row:search.result) std::cout<<row<<" "; std::cout<<"\n"; }
    return 0;
}
