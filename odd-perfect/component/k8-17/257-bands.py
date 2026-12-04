from math import gcd
from sympy import primerange
from pathlib import Path
from collections import defaultdict
import json
root=Path(__file__).resolve().parent
F=65536
A=65535
bands=defaultdict(list)
for p in primerange(F+1,4*F):
    if A*p**4<=F*(p-1)**4: break
    R=A*p
    B=F*(p-1)
    if 3%gcd(R,B):continue
    g=B-R
    lo=max(p+1,B//g+1)
    hi=(3*B-1)//g
    if lo>hi: continue
    for cutoff in (10000,40000,100000,300000,1000000,3000000,12000000,50000000):
        if hi-lo+1<=cutoff:
            band=str(cutoff);break
    else: band='deep'
    bands[band].append((257,p,lo,hi))
summary={}
for name,rows in bands.items():
    (root/f'257-{name}.txt').write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))
    summary[name]=dict(count=len(rows),q_lo=rows[0][1],q_hi=rows[-1][1],work=sum(h-l+1 for _,_,l,h in rows),hi=max(r[3] for r in rows))
(root/'257-bands.json').write_text(json.dumps(summary,indent=2))
print(summary)
