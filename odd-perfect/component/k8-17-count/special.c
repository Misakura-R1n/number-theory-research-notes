#define LIMIT 251000000
#define main generic_main
#include "tail.c"
#undef main
#define NS 16
typedef struct { U a,b; int n; U c[NS],d[NS]; } Bins;
static Bins boxes[1024];
typedef struct { U xlo,xhi,lp,hp,sl,sh; int use_trace; } Interval;
static U with_intervals=0;
static void solve_box(int p6,U A,U a,U d,U h,const Bins *b){
    ++leaves;if(!b->n)return;
    U g=A-a;W N=(W)A*a-g*d;U rx=root(N-1),budget=0;int n=0;
    Interval pieces[NS];
    for(int i=0;i<b->n;++i){
        U xlo=(b->c[i]+h-1)/h,xhi=b->d[i]/h;if(xhi>rx)xhi=rx;
        U lo=(A+xlo+g-1)/g;if(lo<=p6)lo=p6+1;if(!(lo&1))++lo;
        U hi=(A+xhi)/g;if(lo>hi)continue;
        xlo=(U)((W)g*lo-A);
        if(xlo>xhi)continue;
        U nc=(hi-lo)/2+1;
        W sl=((W)2*A+xhi+N/xhi)/g;
        W sh=((W)2*A+xlo+N/xlo)/g;
        if(sl<2*lo)sl=2*lo;
        if(sh<sl)continue;
        W nt=(sh-sl)/(4*g)+1;
        int ut=(nt<nc && sh<=(U)1000000000000000000ULL);
        budget+=ut?(U)nt:nc;
        pieces[n++]=(Interval){xlo,xhi,lo,hi,(U)sl,(U)sh,ut};
    }
    if(n)++with_intervals;
    if(budget>cap){++factor_count;fprintf(deferred,"353 929 %d %llu %llu %llu\n",p6,A,a,budget);return;}
    U mod=4*g;U s0=0;int has_s0=0;
    for(int i=0;i<n;++i){Interval z=pieces[i];
        if(!z.use_trace){
            for(U p=z.lp;p<=z.hp;p+=2){++directs;if(p<=LIMIT && composite[p])continue;
                W x=(W)g*p-A,num=(W)A*(p-1)-d;
                if(num%x)continue;W q=num/x;
                if(q>p && (q&1) && (q>LIMIT || !composite[(U)q]))put_hit(353,929,p6,p,q);
            }
        }else{
            if(!has_s0){s0=(1+d*inv(a,mod))%mod;has_s0=1;}
            U s=ceilcong(z.sl,s0,mod);
            if(s>z.sh)continue;
            W pq=((W)A*(s-1)-d)/g;
            for(;s<=z.sh;s+=mod,pq+=4*A){++traces;
                U t=s/2;W t2=(W)t*t;if(t2<=pq)continue;
                W v=t2-pq;if(!sq64[(U)v&63]||!sq63[v%63]||!sq65[v%65])continue;
                U y=root(v);if((W)y*y!=v)continue;U p=t-y,q=t+y;
                if(p<z.lp || p>z.hp || !(p&1) || !(q&1) || (p<=LIMIT && composite[p]) || (q<=LIMIT && composite[q]))continue;
                W x=(W)g*p-A;if(x<z.xlo || x>z.xhi)continue;
                assert((W)g*p*q==(W)A*(s-1)-d);put_hit(353,929,p6,p,q);
            }
        }
    }
}
int main(int argc,char **argv){
    if(argc!=4)return 2;cap=strtoull(argv[2],0,10);char fn[400];
    snprintf(fn,sizeof(fn),"%s-hits.txt",argv[3]);solutions=fopen(fn,"w");snprintf(fn,sizeof(fn),"%s-deferred.txt",argv[3]);deferred=fopen(fn,"w");
    FILE *fp=fopen(argv[1],"r");assert(fp&&solutions&&deferred);int nb=0;
    while(fscanf(fp,"%llu%llu%d",&boxes[nb].a,&boxes[nb].b,&boxes[nb].n)==3){
        Bins *b=&boxes[nb];assert(nb<1023 && b->n<NS && b->n>=0 && b->a==(nb?boxes[nb-1].b+1:1));
        for(int i=0;i<b->n;i++){assert(fscanf(fp,"%llu%llu",&b->c[i],&b->d[i])==2);assert(b->c[i]<=b->d[i] && (!i || b->d[i-1]<b->c[i]));}
        ++nb;
    }
    U F=256ULL*352*928,R=255ULL*353*929,gap=F-R;assert(gap==1 && boxes[nb-1].b==2*F-1);
    for(U i=0;i<=65;i++){sq64[i*i%64]=1;sq63[i*i%63]=1;sq65[i*i%65]=1;}
    for(U i=2;i*i<=LIMIT;++i)if(!composite[i])for(U j=i*i;j<=LIMIT;j+=i)composite[j]=1;
    int j=0;U hi=3*F-1;assert(hi<=LIMIT);
    for(U p=F+1;p<=hi;p++)if(!composite[p]){
        if((W)R*p*p*p<=(W)F*(p-1)*(p-1)*(p-1))break;
        if(F%p==0 || (p-1)%5==0 || (p-1)%17==0 || (p-1)%353==0 || (p-1)%929==0)continue;
        while(boxes[j].b<p-F)++j;
        U h=(F%3==0 || (p-1)%3==0)?3:1;solve_box((int)p,F*(p-1)/h,R*p/h,3/h,h,&boxes[j]);
    }
    printf("leaves=%llu surviving_bounded_intervals=%llu deferred=%llu direct=%llu traces=%llu hits=%llu\n",leaves,with_intervals,factor_count,directs,traces,hits);
    return 0;
}
