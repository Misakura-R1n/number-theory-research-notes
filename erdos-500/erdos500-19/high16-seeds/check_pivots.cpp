#define EXTENSION_ORDER 16
#define EXTENSION_LIBRARY
#include "../fixed-extremal-18/pivot88.cpp"
#include <limits>
extern "C" __declspec(dllexport) void check_full(const int* olddegree,const unsigned* incidence,
                                                const int* pivots,void (*accept)(const unsigned*)){
    for(int i=0;i<=N;++i){
        ways[i][0]=ways[i][i]=1;
        for(int j=1;j<i;++j)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];
    }
    Search s;
    s.target=70;s.maxnodes=std::numeric_limits<long long>::max();s.accept=accept;
    for(int i=0;i<N;++i){
        s.minimum[i]=70-olddegree[i];
        for(int j=0;j<N;++j){
            auto a=incidence[N*i+j];s.through[i][j]=a;
            s.bounds[i][j]=130-olddegree[i]-olddegree[j]+pc(a);
        }
    }
    int count=*pivots++;
    for(int k=0;k<count;++k){
        int v=*pivots++,g=*pivots++;std::vector<Deg> group(g);
        for(auto& p:group)for(auto& j:p)j=*pivots++;
        s.pivotgens.push_back({v,group});
    }
    s.allpivots(9,15,false);
}
