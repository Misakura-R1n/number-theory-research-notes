#define main tail_driver
#include "tail.c"
#undef main
int main(void){
    unsigned i,A,a,d;
    solutions=stdout;deferred=stderr;cap=10000000;
    for(i=0;i<=65;i++){sq64[i*i%64]=1;sq63[i*i%63]=1;sq65[i*i%65]=1;}
    for(i=2;i*i<=LIMIT;++i)if(!composite[i])for(U j=(U)i*i;j<=LIMIT;j+=i)composite[j]=1;
    while(scanf("%u%u%u",&A,&a,&d)==3)solve(A,a,2,A,a,d);
    return 0;
}
