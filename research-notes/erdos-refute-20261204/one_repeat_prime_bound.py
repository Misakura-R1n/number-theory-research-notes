"""Exact prime-coordinate deletion bound for a repair with the odd half unchanged."""
from array import array
from collections import defaultdict,deque
from fractions import Fraction
from math import gcd
from pathlib import Path
import json
import sys
from sympy import primerange


def test(P,thinned=False):
    root=Path(__file__).resolve().parent
    tag='-thinned' if thinned else ''
    source='one-repeat-thinned.txt' if thinned else 'one-repeat-original.txt'
    used={int(s.split()[0]) for s in (root/source).read_text().splitlines()}
    moduli=[p-1 for p in primerange(5,P+1) if p-1 not in used]
    active=[True]*len(moduli)
    q=[d//gcd(d,4) for d in moduli]
    spf=array('I',range(max(q)+1))
    for f in range(2,int(max(q)**.5)+1):
        if spf[f]==f:
            for m in range(f*f,len(spf),f):
                if spf[m]==m:spf[m]=f
    powers=[]
    through=defaultdict(list)
    scale=defaultdict(lambda:1)
    for i,t in enumerate(q):
        factors=[]
        while t>1:
            f=spf[t];z=1
            while t%f==0:t//=f;z*=f
            factors.append((f,z))
            through[f].append(i)
            scale[f]=max(scale[f],z)
        powers.append(factors)
    scores=defaultdict(int)
    for row in powers:
        for f,z in row:scores[f]+=scale[f]//z
    queue=deque(f for f in scores if scores[f]<scale[f])
    chosen=set()
    while queue:
        f=queue.popleft()
        if f in chosen:continue
        chosen.add(f)
        assert scores[f]<scale[f]
        for i in through[f]:
            if not active[i]:continue
            active[i]=False
            for g,z in powers[i]:
                scores[g]-=scale[g]//z
                if scores[g]<scale[g] and g not in chosen:queue.append(g)
    left=[i for i,a in enumerate(active) if a]
    cap=sum((Fraction(1,q[i]) for i in left),Fraction())
    simple=cap
    # Remaining moduli that are pairwise coprime can be grouped exactly.
    groups=[];divisors=[];remaining=[]
    for i in sorted(left,key=lambda j:q[j]):
        options=[a for a,v in enumerate(divisors) if gcd(v,q[i])==1]
        if options:j=min(options,key=remaining.__getitem__)
        else:
            j=len(groups);groups.append([]);divisors.append(1);remaining.append(Fraction(1))
        groups[j].append(moduli[i]);divisors[j]*=q[i];remaining[j]*=Fraction(q[i]-1,q[i])
    cap=sum((1-z for z in remaining),Fraction())
    r=dict(P=P,candidates=len(q),retained=len(left),simple=str(simple),capacity=str(cap),
           excluded=cap<1,groups=groups)
    (root/f'one-repeat-prime-{P}{tag}.json').write_text(json.dumps(r))
    print(P,len(q),len(left),float(simple),float(cap),'excluded',cap<1,flush=True)


if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg!='--thinned':test(int(arg),'--thinned' in sys.argv)
