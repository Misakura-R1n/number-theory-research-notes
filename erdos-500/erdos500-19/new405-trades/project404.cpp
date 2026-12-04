#include <numeric>
#define EXTENSION_ORDER 17
#define EXTENSION_LIBRARY
#include "../fixed-extremal-18/pivot88.cpp"

extern "C" __declspec(dllexport) long long from404(
    const unsigned* table,long long limit,void (*emit)(const unsigned*)) {
    Search search;
    search.target=80;
    search.M=16;
    search.maxnodes=limit;
    search.accept=emit;
    Deg degree{};
    for(int i=0;i<N;i++){
        for(int j=0;j<N;j++){
            search.through[i][j]=table[N*i+j];
            search.cg[i][j]=pc(table[N*i+j]);
            degree[i]+=search.cg[i][j];
        }
        degree[i]/=2;
    }
    if(std::accumulate(degree.begin(),degree.end(),0)!=1212)return -1;
    State state;
    for(int i=0;i<N;i++){
        state.can[i]=all^(1u<<i);
        // Every seventeen-point deletion of the desired parent is required to have at most 404 edges.
        search.minimum[i]=80-degree[i];
        for(int j=0;j<N;j++)search.bounds[i][j]=149-degree[i]-degree[j]+search.cg[i][j];
    }
    for(int i=0;i<=N;i++){
        ways[i][0]=ways[i][i]=1;
        for(int j=1;j<i;j++)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];
    }
    search.walk(state,all);
    return search.stopped?-search.nodes:search.nodes;
}
