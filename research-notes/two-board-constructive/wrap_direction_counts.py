"""Check small instances of the frozen horizontal-translation weight."""
from collections import Counter
from itertools import combinations
from math import gcd
from random import Random


def counts(n,pts):
    out=Counter()
    for p,q,r in combinations(sorted(pts),3):
        if p[0]==r[0]:continue
        for P,Q,R,c in ((p,q,r,n-r[0]+p[0]),
                        ((p[0]+n,p[1]),(q[0]+n,q[1]),r,r[0]-q[0]),
                        ((p[0]+n,p[1]),q,r,q[0]-p[0])):
            if c==0:continue
            dx=Q[0]-P[0];dy=Q[1]-P[1]
            if dx*(R[1]-P[1])!=dy*(R[0]-P[0]):continue
            g=gcd(dx,dy);u,v=dx//g,dy//g
            out[(u,v) if u>0 else (-u,-v)]+=c
    return out


if __name__=="__main__":
    rng=Random(836164)
    for n in range(3,16):
        for _ in range(8):
            pts={(x,y) for x in range(n) for y in rng.sample(range(n),3)}
            w=counts(n,pts)
            rows=Counter(y for x,y in pts)
            E=sum(max(0,r-3) for r in rows.values())
            partial=sum(w[g] for g in ((1,0),(1,1),(1,-1)))
            assert partial>=n*n+2*((n*n+2)//3)+2*(n//3)*E
    n=33
    pts={(x,y) for x in range(n) for y in range(n) if (x-3*y)%11==0}
    w=counts(n,pts)
    small=sum(a for (u,v),a in w.items() if max(u,abs(v))<=2)
    assert 3*small==5*n*n
    print(f"104 random checks, n={n} affine example small directions {small}; full {sum(w.values())}")
