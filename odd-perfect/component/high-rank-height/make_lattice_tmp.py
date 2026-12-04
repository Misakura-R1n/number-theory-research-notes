from pathlib import Path
s=Path('radical-product.cpp').read_text()
p=s.index('W gcdw(');q=s.index('    W base=',p)
s=s[:p]+'''struct EuclidResult{W g,inv;};
U skipped_lattice;
template<typename UInt,typename Int> EuclidResult solve(UInt A,UInt M,W cap,unsigned Dmax){
    UInt prev=M,cur=A;
    Int b=0,c=1;
    while(cur){
        UInt q=prev/cur,rem=prev%cur;
        Int n=b-static_cast<Int>(q)*c;
        if(cur>Dmax && W(n<0?-n:n)>cap){++skipped_lattice;return {0,0};}
        prev=cur;cur=rem;b=c;c=n;
    }
    if(b<0)b+=static_cast<Int>(M/prev);
    return {prev,static_cast<W>(b)};
}
void products(unsigned len,unsigned first,W A,W F,W d,W cap,unsigned mask){
    ++product_prefixes;
    const unsigned Dmax=31-__builtin_clz(mask);
    EuclidResult res=4*F<=INT64_MAX?
        solve<U,std::int64_t>(U(A),U(4*F),cap,Dmax):
        solve<W,__int128>(A,4*F,cap,Dmax);
    if(!res.g)return;
    W g=res.g,m=4*F/g,inv=res.inv;
'''+s[q:]
s=s.replace('product_prefixes=product_states=leaf_visits=', 'skipped_lattice=product_prefixes=product_states=leaf_visits=')
s=s.replace('<<" product_states "<<product_states','<<" product_states "<<product_states<<" lattice_excluded "<<skipped_lattice')
s=s.replace('W base=1+2*A/d,lower=base*base;','W base=A>=Dmax?1+2*A/d:1,lower=base*base;')
Path('radical-lattice.cpp').write_text(s)
