from pathlib import Path
s=Path('radical-suffix.cpp').read_text()
start=s.index('    U n=V,phi=1,last=')
end=s.index('    ++hits;std::cout',start)
s=s[:start]+'''    U n=V,last=primes[first]-1;unsigned t=t0,j=first;
    W want=(A*V-delta)/F;
    if(V<3||V%2==0)return;
    if(last>=47 && !(V%3 && V%5 && V%7 && V%11 && V%13 && V%17 && V%19 && V%23 && V%29 && V%31 && V%37 && V%41 && V%43 && V%47))return;
    if(last>=97 && !(V%53 && V%59 && V%61 && V%67 && V%71 && V%73 && V%79 && V%83 && V%89 && V%97))return;
    while(t>2){
        U hi=maxfactor(n,t);bool removed=false;
        for(;j<primes.size()&&primes[j]<=hi;++j){
            U p=primes[j];++many_factor_trials;
            if(n%p)continue;
            n/=p;if(n%p==0 || want%(p-1))return;
            want/=(p-1);
            phi_dummy:
            chosen[k-t]=last=p;--t;++j;removed=true;break;
        }
        if(!removed || (want&((W(1)<<t)-1)))return;
    }
    ++many_full_factors;
    if(want>=n)return;
    W sum=W(n)+1-want;
    if(sum>n)return;
    W sq=sum*sum;
    if(sq<=4*W(n))return;
    sq-=4*W(n);
    if(!(0x0202021202030213ULL&(1ULL<<(U(sq)&63))))return;
    U diff=root(sq);
    if(W(diff)*diff!=sq || ((sum-diff)&1))return;
    U p=U((sum-diff)/2),q=U((sum+diff)/2);
    if(p<=last || p>=q || !prime(p) || !prime(q))return;
    chosen[k-2]=p;n=q;
'''.replace('            phi_dummy:\n','')+s[end:]
s=s.replace('if(cap*top<8*(F<<t))','if(cap*top<SUFFIX_THRESHOLD*(F<<t))')
s=s.replace('using U =','''#ifndef SUFFIX_THRESHOLD
#define SUFFIX_THRESHOLD 64
#endif
using U =''')
s=s.replace('for(U i=3;i*i<=q;i+=2)','for(U i=3;i<=q/i;i+=2)')
Path('radical-totient.cpp').write_text(s)
