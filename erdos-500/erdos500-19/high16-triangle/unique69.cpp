// All 70-edge links, at order 16, optionally ruling out a second extremal deletion.
#define EXTENSION_ORDER 16
#define EXTENSION_LIBRARY
#include "../fixed-extremal-18/pivot88.cpp"
#include <limits>

extern "C" __declspec(dllexport) long long collect(const int* olddegree,const unsigned* incidence,
                                             long long cap,void (*accept)(const unsigned*)){
    for(int i=0;i<=N;++i){
        ways[i][0]=ways[i][i]=1;
        for(int j=1;j<i;++j)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];
    }
    Search s;
    s.target=69;
    s.M=15;  // full degree range in a simple graph on 16 vertices
    s.maxnodes=cap;
    s.accept=accept;
    State initial;
    for(int i=0;i<N;++i){
        s.minimum[i]=70-olddegree[i];
        initial.can[i]=all^(1U<<i);
        for(int j=0;j<N;++j){
            auto through=incidence[i*N+j];
            s.through[i][j]=through;
            s.bounds[i][j]=404-275-olddegree[i]-olddegree[j]+pc(through);
        }
    }
    s.walk(initial,all);return s.stopped?-s.nodes:s.nodes;
}
