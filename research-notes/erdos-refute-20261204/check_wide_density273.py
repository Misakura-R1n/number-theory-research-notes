"""Exact coverage on base fibers using disjoint CRT groups. Extra classes can only help."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import argparse,json


@cache
def factors(n):
    m=n;out=[];p=2
    while p*p<=m:
        a=1
        while m%p==0:m//=p;a*=p
        if a>1:out.append((p,a))
        p+=1 if p==2 else 2
    if m>1:out.append((m,m))
    return tuple(out)


def verify(candidate,B,groups=()):
    obj=json.loads(Path(candidate).read_text()); ban=set(obj['ban']); seen=set();N=obj['period']
    assert N%B==0
    base=bytearray(B); usable=[];maxpow={};bb=dict(factors(B))
    for m,r in obj['classes']:
        assert 0<=r<m and m>=2 and m not in ban|seen and N%m==0 and factors(2*m+1)==((2*m+1,2*m+1),)
        seen.add(m);g=gcd(B,m)
        if m==g:
            base[r::m]=b'1'*(1+(B-1-r)//m);continue
        ex=factors(m//g)
        for p,pa in ex:maxpow[p]=max(maxpow.get(p,1),pa)
        usable.append((g,r,ex))
    blocks={p:(p,) for p in maxpow}
    for group in groups:
        group=tuple(sorted({p for p in group if p in maxpow}))
        for p in group:assert blocks[p]==(p,);blocks[p]=group
    sets=defaultdict(list)
    for g,r,ex in usable:
        block=blocks[ex[0][0]]
        if all(blocks[p]==block for p,pa in ex):sets[block].append((g,r,ex))
    R=[j for j in range(B) if not base[j]];survive=[1]*len(R);rad=1
    for block,terms in sets.items():
        Q=prod(maxpow[p] for p in block);rad*=Q
        offset={p:prod(maxpow[v] for v in block[:i]) for i,p in enumerate(block)}
        full=(1<<Q)-1
        @cache
        def bitmask(spec):
            out=full
            for p,pa,a in spec:
                run=offset[p];shift=(1<<run)-1
                # Consecutive q-digit residues repeat on positions spaced by pa*run.
                step=pa*run
                periodic=((1<<Q)-1)//((1<<step)-1)
                out &= shift*periodic<<(a*run)
            return out
        masks=[0]*B
        for g,r,ex in terms:
            spec=tuple((p,pa,(r//bb.get(p,1))%pa) for p,pa in ex)
            bits=bitmask(spec)
            for j in range(r%g,B,g):masks[j]|=bits
        for i,j in enumerate(R):survive[i]*=Q-masks[j].bit_count()
        bitmask.cache_clear()
    v=F(sum(survive),B*rad)
    return dict(base=B,grouped=groups,used=sum(len(t) for t in sets.values())+len(seen)-len(usable),
               classes=len(seen),numerator=v.numerator,denominator=v.denominator,uncovered_upper=float(v))


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('candidate',type=Path);ap.add_argument('B',type=int);ap.add_argument('--group',action='append',default=[]);ap.add_argument('--out',type=Path);a=ap.parse_args()
    res=verify(a.candidate,a.B,[tuple(map(int,s.split(','))) for s in a.group]);print(res,flush=True)
    if a.out:a.out.write_text(json.dumps(res))
