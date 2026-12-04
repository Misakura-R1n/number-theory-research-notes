"""Allow a prime coordinate of total cost <2 to be used on only one parity."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from functools import cache
from math import gcd,prod
from sympy import factorint,primerange
from smooth273 import core_masks,find_sieves,prime_part


def range_test(P,B=30):
    universe={(p-1)//2 for p in primerange(5,P+1)}
    fs={m:factorint(m) for m in universe}
    def totals(pool):
        s=defaultdict(lambda:F())
        for m in pool:
            for q,e in fs[m].items():s[q]+=F(1,q**e)
        return s
    def peel(pool):
        while True:
            t=totals(pool);remove={q for q,v in t.items() if v<1}
            if not remove:return pool,t
            pool={m for m in pool if remove.isdisjoint(fs[m])}
    universe,t=peel(universe)
    single=sorted(q for q,w in t.items() if w<2 and B%q)
    core=tuple(sorted(m for m in universe if B%m==0))
    masks=core_masks(B,core);gs=tuple(sorted({gcd(m,B) for m in universe}))
    @cache
    def prof(x):
        if not x: return None
        return tuple(F(g*max(sum((x>>i)&1 for i in range(r,B,g)) for r in range(g)),x.bit_count()) for g in gs)
    def maximal(A):
        return [a for a in A if not any(b!=a and all(v<=w for v,w in zip(a,b)) for b in A)]
    states=set()
    for split in product((0,1),repeat=len(core)):
        groups=[tuple(m for m,i in zip(core,split) if i==j) for j in range(2)]
        ps=[set(prof(x) for x in masks(group)) for group in groups]
        assert None not in ps[0] and None not in ps[1]
        states.update(product(*map(maximal,ps)))
    @cache
    def measures(pool):
        pool,t=peel(set(pool))
        sel=find_sieves(pool-set(core),sorted((q for q in t if B%q),reverse=True))
        dead={m for ms in sel.values() for m in ms}
        fac={q:1/(1-sum(F(1,prime_part(m,q)) for m in ms)) for q,ms in sel.items()}
        return {m:F(1,m)*prod(fac.get(q,F(1)) for q in fs[m]) for m in pool-dead-set(core)}
    worst=F(); tested=0
    gidx={g:i for i,g in enumerate(gs)}
    for owners in product((0,1),repeat=max(0,len(single)-1)):
        assign=dict(zip(single,(0,)+owners)) if single else {}
        allowed=[frozenset(m for m in universe if all(assign.get(q,j)==j for q in fs[m])) for j in range(2)]
        A,C=map(measures,allowed)
        by=defaultdict(lambda:[F(),F()])
        for m in set(A)|set(C):
            x=A.get(m,F());y=C.get(m,F());key=gidx[gcd(m,B)], (y/x if x else None)
            by[key][0]+=x;by[key][1]+=y
        for p0,p1 in states:
            xys=[(u*p0[i],v*p1[i]) for (i,_),(u,v) in by.items()]
            # Convex piecewise-linear function. The real-valued slope only
            # chooses a test weight. Its exact evaluation certifies the bound.
            total_y=sum(float(y) for x,y in xys)
            slope=-total_y;w=F(1)
            for u,x,y in sorted((y/(x+y),x,y) for x,y in xys if x+y):
                slope+=float(x+y)
                if slope>=-1e-13:w=u;break
            val=sum(max(w*x,(1-w)*y) for x,y in xys)
            worst=max(worst,val);tested+=1
    return worst,tested,single

if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser();a.add_argument('P',nargs='+',type=int);a.add_argument('--base',type=int,default=30);o=a.parse_args()
    for p in o.P:
        z,t,s=range_test(p,o.base);print(p,s,t,float(z),z,flush=True)
