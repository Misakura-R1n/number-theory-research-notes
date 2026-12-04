from pathlib import Path
from math import log, lcm, prod, exp
from sympy import primerange
from scan import J, BASE, CUT
import json
primes=list(primerange(2,65522))
rows=[]
for cutoff in (13,17,19,23,29,31,37,41,43,47,53):
    b=lcm(BASE,prod(primerange(cutoff+1)))
    for last in (16,24):
        js=[j for j in J if j<=last]
        logss=sum(log(1-(0 if b%p==0 else len({j%p for j in js}))/p)-len(js)*log(1-1/p) for p in primes)
        estimates={}
        for count in (10**11,10**12,10**13):
            first=CUT//b+1
            # Uniform midpoint quadrature for the parameter interval.
            mean=sum(exp(logss-sum(log(log((first+count*(i+0.5)/1024)*b/j)) for j in js)) for i in range(1024))/1024
            estimates[str(count)]=count*mean
        rows.append(dict(B=b,cutoff=cutoff,mandatory_last=last,expected=estimates))
for last in (16,24):
    print('last',last)
    for x in rows:
        if x['mandatory_last']==last:
            print(x['cutoff'],[round(v,5) for v in x['expected'].values()])
(Path(__file__).parent/'hardy-littlewood-ranking.json').write_text(json.dumps(rows,indent=2),encoding='utf-8')
