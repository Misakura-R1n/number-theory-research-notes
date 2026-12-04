// Enumerate one-vertex extensions of a 405-edge parent of order 17.
#define EXTENSION_ORDER 17
#define EXTENSION_LIBRARY
#include "../fixed-extremal-18/pivot88.cpp"

extern "C" __declspec(dllexport) long long enumerate18(
    int total, const unsigned* table, long long limit, void (*emit)(const unsigned*)) {
    if (total<480 || total>483 || !emit) return -1;
    Search search;
    search.target=total-405;
    search.M=N-1; search.accept=emit; search.maxnodes=limit;
    std::array<int,N> degree{};
    for(int i=0;i<N;++i) {
        for(int j=0;j<N;++j) {
            search.through[i][j]=table[N*i+j];
            search.cg[i][j]=pc(table[N*i+j]);
            degree[i]+=search.cg[i][j];
        }
        degree[i]/=2;
    }
    State state;
    for(int i=0;i<N;++i) {
        state.can[i]=all^(1U<<i);
        search.minimum[i]=total-405-degree[i];
        for(int j=0;j<N;++j)
            search.bounds[i][j]=total-335-degree[i]-degree[j]+search.cg[i][j];
    }
    for(int i=0;i<=N;++i) {
        ways[i][0]=ways[i][i]=1;
        for(int j=1;j<i;++j)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];
    }
    search.walk(state,all);
    return search.stopped?-search.nodes:search.nodes;
}
