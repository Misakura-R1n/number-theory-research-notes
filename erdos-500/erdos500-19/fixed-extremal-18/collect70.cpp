#define EXTENSION_ORDER 16
#define EXTENSION_LIBRARY
#include "pivot88.cpp"

extern "C" __declspec(dllexport) void collect70(const int* olddeg,const unsigned* tr,void (*emit)(const unsigned*)){
    for(int i=0;i<=N;++i){ways[i][0]=ways[i][i]=1;for(int j=1;j<i;++j)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];}
    Search s;s.target=70;s.M=11;s.maxnodes=9223372036854775807LL;s.accept=emit;
    State state;
    for(int i=0;i<N;++i){
        s.minimum[i]=70-olddeg[i];
        state.can[i]=all^(1U<<i);
        for(int j=0;j<N;++j){
            unsigned a=tr[N*i+j];
            s.through[i][j]=a;
            s.bounds[i][j]=130-olddeg[i]-olddeg[j]+pc(a);
        }
    }
    s.walk(state,all);
}
extern "C" __declspec(dllexport) void collect70single(const int* olddeg,const unsigned* tr,void (*emit)(const unsigned*)){
    for(int i=0;i<=N;++i){ways[i][0]=ways[i][i]=1;for(int j=1;j<i;++j)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];}
    Search s;s.target=70;s.M=11;s.maxnodes=9223372036854775807LL;s.accept=emit;
    State state;
    for(int i=0;i<N;++i){
        s.minimum[i]=71-olddeg[i];
        state.can[i]=all^(1U<<i);
        for(int j=0;j<N;++j){
            unsigned a=tr[N*i+j];s.through[i][j]=a;
            s.bounds[i][j]=130-olddeg[i]-olddeg[j]+pc(a);
        }
    }
    s.walk(state,all);
}

extern "C" __declspec(dllexport) void collect70max(const int* olddeg,const unsigned* tr,const int* pivots,
                                                  void (*emit)(const unsigned*)){
    for(int i=0;i<=N;++i){ways[i][0]=ways[i][i]=1;for(int j=1;j<i;++j)ways[i][j]=ways[i-1][j-1]+ways[i-1][j];}
    Search s;s.target=70;s.maxnodes=9223372036854775807LL;s.accept=emit;
    for(int i=0;i<N;++i){
        s.minimum[i]=70-olddeg[i];
        for(int j=0;j<N;++j){
            unsigned a=tr[N*i+j];
            s.through[i][j]=a;
            s.bounds[i][j]=130-olddeg[i]-olddeg[j]+pc(a);
        }
    }
    int count=*pivots++;
    for(int q=0;q<count;q++){
        int v=*pivots++,ng=*pivots++;
        std::vector<Deg> gen(ng);
        for(auto& p:gen)for(int& a:p)a=*pivots++;
        s.pivotgens.push_back({v,gen});
    }
    s.allpivots(9,11,false);
}
