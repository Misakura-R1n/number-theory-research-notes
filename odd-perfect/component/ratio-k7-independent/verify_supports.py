"""Replay every branch and each certified two-factor leaf independently with integer arithmetic."""
from pathlib import Path
from math import gcd,isqrt,prod
from functools import lru_cache
from collections import Counter
from itertools import product
import json,gzip,ast,sys

root=Path(__file__).resolve().parent
@lru_cache(None)
def trial_prime(n):
    return n>=2 and (n==2 or n%2 and all(n%j for j in range(3,isqrt(n)+1,2)))
def enum():
    factors={(tuple(s),k,d):f for s,k,d,f in map(json.loads,gzip.decompress((root/'tail-factors.jsonl.gz').read_bytes()).splitlines())}
    used=set();factor_primes=set();rows=set();counts=Counter()
    def record(S,p,q):
        if p<=S[-1] or p>=q or p%2==0 or q%2==0:return
        rows.add(S+(p,q))
    def walk(S,R,F,d,k):
        t=k-len(S);g=F-R
        if g<=0 or d%gcd(R,F):return
        counts['nodes']+=1;lo=max(S[-1]+1,F//g+1)
        if t==2:
            counts['leaves']+=1
            N=F*R-g*d
            if N<=0:return
            hi=(F+isqrt(N-1))//g
            if hi<lo:return
            if hi-lo<=800:
                for p in range(lo+(lo%2==0),hi+1,2):
                    x=g*p-F
                    if N%x or (F+N//x)%g:continue
                    record(S,p,(F+N//x)//g)
            else:
                key=(S,k,d);fac=factors[key];assert key not in used;used.add(key)
                assert prod(p**e for p,e in fac)==N and all(e>=1 for p,e in fac)
                factor_primes.update(p for p,e in fac)
                Z=[1];maxx=isqrt(N-1)
                for p,e in fac:
                    orig=Z[:];y=1
                    for _ in range(e):
                        y*=p
                        if y>maxx:break
                        Z.extend(y*z for z in orig if z<=maxx//y)
                for x in Z:
                    if (F+x)%g or (F+N//x)%g:continue
                    record(S,(F+x)//g,(F+N//x)//g)
            return
        upper=(t*F-1)//g
        for p in range(lo+(lo%2==0),upper+1,2):
            if R*p**t<=F*(p-1)**t:break
            if trial_prime(p):walk(S+(p,),R*p,F*(p-1),d,k)
    for k in range(3,8):
        for p in range(3,2*k,2):
            if not trial_prime(p) or p**k<=2*(p-1)**k:continue
            for d in range(1,k+p-1,2):walk((p,),p,2*(p-1),d,k)
    assert used==set(factors)
    return rows,factor_primes,{**counts,'factorizations':len(used)}
def main():
    rows,fac,counts=enum()
    sources={tuple(ast.literal_eval(s[2:s.rindex(']')+1])) for s in (root/'supports.log').read_text().splitlines() if s.startswith('S ')}
    composites=root/'excluded-integer-pairs.json'
    if '--make' in sys.argv:
        from sympy import factorint,isprime
        exc={}
        for S in sorted(rows-sources):
            pair=None
            for p in S[-2:]:
                f=next((d for d in range(2,1000) if d<p and p%d==0),None)
                if f:pair=(p,f);break
            if pair is None:
                for p in S[-2:]:
                    if isprime(p): continue
                    f=min(factorint(p));assert f<p
                    pair=(p,int(f));break
            assert pair,S
            exc[S]=pair
        composites.write_text(json.dumps([{'S':s,'x':x,'f':f} for s,(x,f) in exc.items()])+'\n')
    exc=json.loads(composites.read_text())
    assert rows==({tuple(a['S']) for a in exc}|sources) and len(rows)==len(exc)+len(sources)
    for a in exc:
        s,x,f=a['S'],a['x'],a['f']
        assert x in s[-2:] and 1<f<x and x%f==0
    for s in sources:fac.update(s)
    (root/'factor-primes.txt').write_text(''.join(str(p)+'\n' for p in sorted(fac)))
    out={**counts,'candidate_supports':len(sources),'integer_candidates':len(rows),'composite_candidates':len(exc),'distinct_primes':len(fac)}
    (root/'support-audit.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':main()
