"""Rebuild both fixed-half obstructions independently with the standard library."""
from fractions import Fraction
from math import gcd,isqrt,prod
from pathlib import Path
import json
import sys
from collections import defaultdict
from check_lift273 import prime


root=Path(__file__).resolve().parent
thinned='--thinned' in sys.argv
tag='-thinned' if thinned else ''
source='one-repeat-thinned.txt' if thinned else 'one-repeat-original.txt'
used={int(s.split()[0]) for s in (root/source).read_text().splitlines()}
def eff(d):return d//gcd(d,4)
def check_coprime(qs):
    m=1
    for q in qs:
        assert gcd(q,m)==1
        m*=q

data=json.loads((root/f'one-repeat-repair-bound{tag}.json').read_text())
N=data['limit']
groups=data['groups']
pool={d for d in range(4,4*N+1,2) if d not in used and prime(d+1) and eff(d)<=N}
listed=[d for group in groups for _,d in group]
assert set(listed)==pool and len(listed)==len(pool)
marginals=[]
for group in groups:
    qs=[eff(d) for _,d in group]
    assert qs==sorted(qs) and all(q==eff(d) for q,d in group)
    check_coprime(qs)
    mass=Fraction(1)
    for q in qs:
        marginals.append(mass/q)
        mass*=Fraction(q-1,q)
size=355 if thinned else 358
top=sorted(marginals,reverse=True)[:size]
assert len(top)==size and min(top)>=Fraction(1,N+1) and sum(top)==Fraction(data['upper_for_one_less'])<1

P=80000 if thinned else 100000
cert=json.loads((root/f'one-repeat-prime-{P}{tag}.json').read_text())
pool={d for d in range(4,cert['P'],2) if d not in used and prime(d+1)}
assert cert['P']==P and len(pool)==cert['candidates']
def factors(q):
    f=2
    while f*f<=q:
        power=1
        while q%f==0:
            q//=f
            power*=f
        if power>1:yield f,power
        f+=1
    if q>1:yield q,q
fac={d:dict(factors(eff(d))) for d in pool}
while True:
    total=defaultdict(Fraction)
    for d in pool:
        for f,z in fac[d].items():total[f]+=Fraction(1,z)
    drop={f for f,m in total.items() if m<1}
    if not drop:break
    pool={d for d in pool if drop.isdisjoint(fac[d])}
groups=cert['groups']
all_d=[d for group in groups for d in group]
assert len(pool)==len(all_d)==cert['retained'] and set(all_d)==pool
cap=Fraction(0)
for group in groups:
    qs=[eff(d) for d in group]
    check_coprime(qs)
    cap+=1-prod(Fraction(q-1,q) for q in qs)
assert cap==Fraction(cert['capacity'])<1
print('Verified',size,'class obstruction and p <=',P,'obstruction')
