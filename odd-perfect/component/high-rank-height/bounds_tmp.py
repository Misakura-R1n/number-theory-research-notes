from pathlib import Path
for n in ['radical-fast.cpp','radical-product.cpp']:
 p=Path(n);s=p.read_text().replace('if(len && A>=31-__builtin_clz(mask))','if(len && A>=static_cast<unsigned>(31-__builtin_clz(mask)))')
 s=s.replace('U bound=root(X/init);if(bound>800000000)return 3;','''// If p is the penultimate prime then p<2F/(F-A)<=2A+2.
    // Since X>=A*p*q>A*p^2, we get (p-2)^3<2X.
    U cubic=static_cast<U>(std::cbrt((long double)(2*X)));
    while(W(cubic)*cubic*cubic>2*X)--cubic;
    while(W(cubic+1)*(cubic+1)*(cubic+1)<=2*X)++cubic;
    U bound=std::min(root(X/init),cubic+2);if(bound>800000000)return 3;''')
 s=s.replace('sieve(std::max<U>(1000,bound+200));','sieve(std::max<U>(1000,bound+2000));\n    if(primes.back()<=bound)std::abort();')
 s=s.replace('if(near<primes.size() && primes[near]<hi && hi-primes[near]>500){','if(cap<=UINT64_MAX && near<primes.size() && primes[near]<hi && hi-primes[near]>500){')
 p.write_text(s)
