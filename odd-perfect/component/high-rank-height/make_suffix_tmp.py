from pathlib import Path
s=Path('radical-lattice.cpp').read_text()
at=s.index('void walk(')
code=r'''
U many_prefixes,many_residues,many_factor_trials,many_full_factors;
U maxfactor(U n,unsigned t){
    U u=static_cast<U>(std::pow(static_cast<long double>(n),1.0L/t));
    auto within=[&](U v){W a=1;for(unsigned i=0;i<t;++i){a*=v;if(a>n)return false;}return true;};
    while(!within(u))--u;
    while(within(u+1))++u;
    return u;
}
void test_suffix(unsigned len,unsigned first,W A,W F,U V,unsigned delta){
    const unsigned t0=k-len;
    U n=V,phi=1,last=primes[first]-1;unsigned t=t0,j=first;
    W want=(A*V-delta)/F;
    if(V<3||V%2==0)return;
    while(t>=2){
        U hi=maxfactor(n,t);bool removed=false;
        for(;j<primes.size()&&primes[j]<=hi;++j){
            U p=primes[j];++many_factor_trials;
            if(n%p)continue;
            n/=p;if(n%p==0)return;
            phi*=p-1;chosen[k-t]=last=p;--t;++j;removed=true;break;
        }
        if(!removed)return;
    }
    if(n<=last)return;
    ++many_full_factors;
    if(W(phi)*(n-1)!=want||!prime(n))return;
    ++hits;std::cout<<"SUPPORT "<<k<<" "<<delta<<" "<<out(A*V);
    for(unsigned i=0;i<k-1;++i)std::cout<<" "<<chosen[i];
    std::cout<<" "<<n<<"\n";
}
void many(unsigned len,unsigned j,W A,W F,W cap,unsigned mask){
    ++many_prefixes;const unsigned t=k-len,Dmax=31-__builtin_clz(mask);
    W mod=F<<t;
    EuclidResult res=mod<=INT64_MAX?
        solve<U,std::int64_t>(U(A),U(mod),cap,Dmax):solve<W,__int128>(A,mod,cap,Dmax);
    if(!res.g)return;
    W m=mod/res.g;
    for(;mask;mask&=mask-1){
        unsigned D=__builtin_ctz(mask);if(D%res.g)continue;
        W first=((D/res.g)*res.inv)%m;
        for(W z=first;z<=cap;z+=m){
            ++many_residues;
            if(z==0 || A*z<D || (A*z-D)%F)continue;
            test_suffix(len,j,A,F,U(z),D);
        }
    }
}
'''
s=s[:at]+code+s[at:]
x='''    if(t==2){
        ++leaf_visits;'''
y='''    if(t>2 && len && cap<=UINT64_MAX && near<primes.size()){
        const unsigned top=31-__builtin_clz(mask);
        if(cap*top<8*(F<<t)){many(len,near,A,F,cap,mask);return;}
    }
    if(t==2){
        ++leaf_visits;'''
s=s.replace(x,y)
s=s.replace('skipped_lattice=product_prefixes=', 'many_prefixes=many_residues=many_factor_trials=many_full_factors=skipped_lattice=product_prefixes=')
s=s.replace('<<" product_states "<<product_states','<<" suffix_calls "<<many_prefixes<<" suffix_residues "<<many_residues<<" suffix_factortests "<<many_factor_trials<<" suffix_completed "<<many_full_factors<<" product_states "<<product_states')
s=s.replace('std::cout<<"COMPLETE "<<out(X)<<"\\n";','std::cout<<"COMPLETE "<<out(X)<<"\\n";return 0;')
Path('radical-suffix.cpp').write_text(s)
