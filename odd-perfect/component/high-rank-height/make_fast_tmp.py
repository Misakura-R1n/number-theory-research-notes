from pathlib import Path
p=Path('radical.cpp'); s=p.read_text()
start=s.index('        const U maxp=root(cap);'); end=s.index('        return;\n    }\n    for(unsigned j=near',start)
s=s[:start]+'''        const U maxp=root(cap);
        W lim=(2*F-1)/d;
        U hi=lim<maxp?(U)lim:maxp;
        if(near>=primes.size() || primes[near]>hi)return;
        const unsigned Dmax=31-__builtin_clz(mask);
        auto fits=[&](U p){return W(p)*(F*(p-1)-Dmax)<=cap*(d*p-F);};
        if(!fits(hi))return;
        if(!fits(primes[near])){
            auto j=std::lower_bound(primes.begin()+near,primes.end(),hi);
            auto pos=std::partition_point(primes.begin()+near,j,[&](unsigned p){return !fits(p);});
            near=unsigned(pos-primes.begin());
        }
        for(unsigned j=near;j<primes.size()&&primes[j]<=hi;++j){
            U p=primes[j];
            if(A*p*p<=F*(p-1)*(p-1))break;
            ++p_tested;
            W h=d*p-F, B=F*(p-1);
            W rem=B<=UINT64_MAX?W(U(B)%U(h)):B%h;
            if(rem>Dmax)continue;
            for(W v=rem;v<=Dmax;v+=h){
                unsigned delta=unsigned(v);
                if(!(mask&(1u<<delta)))continue;
                ++divisions;
                W q=(B-delta)/h;
                if(q<=p || q>cap/p)continue;
                ++integral;
                if(q>UINT64_MAX)std::abort();
                if(!prime(U(q)))continue;
                ++hits;
                std::cout<<"SUPPORT "<<k<<" "<<delta<<" "<<out(A*p*q);
                for(unsigned i=0;i<len;++i)std::cout<<" "<<chosen[i];
                std::cout<<" "<<p<<" "<<U(q)<<"\\n";
            }
        }
'''+s[end:]
# Insert the size test before the lower-bound search in the prime table.
old='''    unsigned near=first;
    if(len){'''
new='''    unsigned near=first;
    if(len && A>=31-__builtin_clz(mask)){
        W y=1+(t*A)/d;
        if(y>cap)return;
        W pow=1;
        for(unsigned i=0;i<t;++i){
            if(y>UINT64_MAX){if(pow>cap/y)return;}
            else if(pow>cap/y)return;
            pow*=y;
        }
    }
    if(len){'''
s=s.replace(old,new); s=s.replace('if(y>UINT64_MAX){if(pow>cap/y)return;}\n            else if(pow>cap/y)return;','if(pow>cap/y)return;')
s=s.replace('        W pow=1;','        W cutoff=cap/y, pow=1;').replace('if(pow>cap/y)return;','if(pow>cutoff)return;')
Path('radical-fast.cpp').write_text(s)
