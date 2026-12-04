#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <assert.h>
typedef unsigned long long U;
typedef __uint128_t W;
typedef __int128_t I;
#ifndef LIMIT
#define LIMIT 58000000
#endif
static unsigned char composite[LIMIT+1], sq64[64], sq63[63], sq65[65];
static U hits, factor_count, leaves, directs, traces;
static FILE *solutions,*deferred;
static U cap;
static U gcd64(U a,U b){while(b){U r=a%b;a=b;b=r;}return a;}
static void outw(FILE *f,W n) {
    char buf[41];int i=40;buf[i]=0; do{buf[--i]='0'+n%10;n/=10;}while(n);fputs(buf+i,f);
}
static U root(W n) {
    U r=(U)sqrtl((long double)n);
    while((W)r*r>n)--r;
    while((W)(r+1)*(r+1)<=n)++r;
    return r;
}
static U inv(U a,U m) {
    U r=m,t=a%m; I u=0,v=1;
    while(t){U q=r/t,nr=r%t;I nu=u-(I)q*v;r=t;t=nr;u=v;v=nu;}
    assert(r==1);u%=(I)m;return u<0 ? u+m : u;
}
static void put_hit(int p4,int p5,int p6,W p,W q){
    ++hits;fprintf(solutions,"%d %d %d ",p4,p5,p6);outw(solutions,p);fputc(' ',solutions);outw(solutions,q);fputc('\n',solutions);
}
static U ceilcong(U lo,U a,U m) {
    return lo+(a>=lo%m ? a-lo%m : m-(lo%m-a));
}
static void solve(int p4,int p5,int p6,U A,U a,U d) {
    ++leaves;
    U g=A-a; W N=(W)A*a-g*d;
    U cut=root(N/g);
    U lp=(A/g+1>p6+1 ? A/g+1 : p6+1); if(!(lp&1))++lp;
    U hp=(A+cut)/g;
    U ssmin=2*lp;
    U ssmax=(U)(((W)2*A+cut+1+N/(cut+1))/g);
    // At x above sqrt(N), the pair cannot be increasing.
    // If the interval starts at x above the breakpoint, use x=g*lp-A to tighten the trace maximum.
    W xlo=(W)g*lp-A;
    if(xlo>cut+1){
        if(xlo>N/xlo || (xlo==N/xlo && N%xlo==0))ssmax=0;
        else ssmax=(U)(((W)2*A+xlo+N/xlo)/g);
    }
    U est=(hp>=lp ? 1+(hp-lp)/2 : 0)+(ssmax>=ssmin ? 1+(ssmax-ssmin)/(4*g) : 0);
    if(est>cap){
        ++factor_count;fprintf(deferred,"%d %d %d %llu %llu %llu\n",p4,p5,p6,A,a,est);return;
    }
    if(hp>=lp)for(U p=lp;p<=hp;p+=2){
        ++directs;
        if(p<=LIMIT && composite[p])continue;
        W x=(W)g*p-A;
        W num=(W)A*(p-1)-d;
        if(num%x)continue;
        W q=num/x;
        if(q>p && q%2 && (q>LIMIT || !composite[(U)q]))put_hit(p4,p5,p6,p,q);
    }
    if(ssmax<ssmin)return;
    U mod=4*g, s0=(1+d*inv(a,mod))%mod;
    for(U s=ceilcong(ssmin,s0,mod);s<=ssmax;s+=mod){
        ++traces;
        W ss=(W)s*s, fourpq=4*((W)A*(s-1)-d)/g;
        if(ss<=fourpq)continue;
        W v=ss-fourpq;
        if(!sq64[(U)v&63] || !sq63[v%63] || !sq65[v%65])continue;
        U u=root(v); if((W)u*u!=v || (s-u)%2)continue;
        U p=(s-u)/2,q=(s+u)/2;
        if(p<lp || !((W)g*p>A+cut) || !(p%2) || !(q%2) ||
          (p<=LIMIT && composite[p]) || (q<=LIMIT && composite[q]))continue;
        assert((W)g*p*q==(W)A*(s-1)-d);put_hit(p4,p5,p6,p,q);
    }
}
int main(int argc,char **argv) {
    if(argc!=6){fprintf(stderr,"Usage: scan prefixes cutoff fourth_min fourth_max outputprefix\n");return 2;}
    cap=strtoull(argv[2],0,10);int a4=atoi(argv[3]),b4=atoi(argv[4]);
    char fn[400];snprintf(fn,sizeof(fn),"%s-hits.txt",argv[5]);solutions=fopen(fn,"w");snprintf(fn,sizeof(fn),"%s-deferred.txt",argv[5]);deferred=fopen(fn,"w");
    FILE *fp=fopen(argv[1],"r");assert(fp&&solutions&&deferred);
    for(int i=0;i<=65;i++){sq64[i*i%64]=1;sq63[i*i%63]=1;sq65[i*i%65]=1;}
    for(int i=2;i*i<=LIMIT;++i)if(!composite[i])for(int j=i*i;j<=LIMIT;j+=i)composite[j]=1;
    int p4,p5,lo,hi,prefixes=0;
    while(fscanf(fp,"%d%d%d%d",&p4,&p5,&lo,&hi)==4){
        if(p4<a4 || p4>b4)continue;
        assert(hi<=LIMIT);
        U R=255ULL*p4*p5,F=256ULL*(p4-1)*(p5-1),gap=F-R;
        assert(R%3==0 && 3%gcd64(F,R)==0 && p5<lo && lo==(F/gap+1>p5+1 ? F/gap+1 : p5+1) && hi==(3*F-1)/gap);
        ++prefixes;
        for(int p=lo;p<=hi;++p)if(!composite[p]){
            if((W)R*p*p*p<=(W)F*(p-1)*(p-1)*(p-1))break;
            if(F%p==0 || (p-1)%5==0 || (p-1)%17==0 || (p-1)%p4==0 || (p-1)%p5==0)continue;
            U h=(F%3==0 || (p-1)%3==0) ? 3 : 1;
            solve(p4,p5,p,F*(p-1)/h,R*p/h,3/h);
        }
    }
    printf("prefixes=%d leaves=%llu deferred=%llu direct=%llu traces=%llu hits=%llu\n",prefixes,leaves,factor_count,directs,traces,hits);
    fclose(solutions);fclose(deferred);fclose(fp);return 0;
}

