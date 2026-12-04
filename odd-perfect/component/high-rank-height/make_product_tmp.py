from pathlib import Path
s=Path('radical-fast.cpp').read_text()
pos=s.index('void walk(')
new=r'''
U product_prefixes,product_states;
W gcdw(W x,W y){while(y){W t=x%y;x=y;y=t;}return x;}
W inverse(W a,W m){
    W x=a,y=m;
    __int128 u=1,v=0;
    while(y){
        W q=x/y,r=x%y;x=y;y=r;
        __int128 c=u-static_cast<__int128>(q)*v;u=v;v=c;
    }
    if(x!=1)std::abort();
    if(u<0)u+=static_cast<__int128>(m);
    return static_cast<W>(u);
}
void products(unsigned len,unsigned first,W A,W F,W d,W cap,unsigned mask){
    ++product_prefixes;W g=gcdw(A,F),m=4*F/g,inv=inverse(A/g,m);
    W base=1+2*A/d,lower=base*base;
    for(;mask;mask&=mask-1){
        unsigned delta=__builtin_ctz(mask);
        if(delta%g)continue;
        W z=((delta/g)*inv)%m;
        if(z<lower)z+=((lower-z+m-1)/m)*m;
        for(;z<=cap;z+=m){
            ++product_states;
            W v=d*z+delta;
            if(v%F)std::abort();
            W sum=1+v/F,ss=sum*sum,four=4*z;
            if(ss<=four)continue;
            W square=ss-four;unsigned m64=U(square)&63;
            if(!(0x0202021202030213ULL&(1ULL<<m64)))continue;
            U dif=root(square);if(W(dif)*dif!=square || ((sum-dif)&1))continue;
            W p=(sum-dif)/2,q=(sum+dif)/2;
            if(p<primes[first] || p>=q || q>UINT64_MAX)continue;
            if(!prime(U(p))||!prime(U(q)))continue;
            if(A*z-F*(p-1)*(q-1)!=delta)std::abort();
            ++hits;std::cout<<"SUPPORT "<<k<<" "<<delta<<" "<<out(A*z);
            for(unsigned i=0;i<len;++i)std::cout<<" "<<chosen[i];
            std::cout<<" "<<U(p)<<" "<<U(q)<<"\n";
        }
    }
}
'''
s=s[:pos]+new+s[pos:]
needle='''        for(unsigned j=near;j<primes.size()&&primes[j]<=hi;++j){'''
ins='''        if(near<primes.size() && primes[near]<hi && hi-primes[near]>500){
            W range=hi-primes[near], gmax=Dmax;
            if((cap/F+1)*gmax*__builtin_popcount(mask)*40<range){
                products(len,near,A,F,d,cap,mask);return;
            }
        }
'''
s=s.replace(needle,ins+needle)
s=s.replace('leaf_visits=p_tested=divisions=integral=hits=0;','product_prefixes=product_states=leaf_visits=p_tested=divisions=integral=hits=0;')
s=s.replace('<<" D_tests "<<divisions','<<" product_prefixes "<<product_prefixes<<" product_states "<<product_states<<" D_tests "<<divisions')
s=s.replace('if(len && A>=31-__builtin_clz(mask))','if(len && A>=static_cast<unsigned>(31-__builtin_clz(mask)))')
Path('radical-product.cpp').write_text(s)
