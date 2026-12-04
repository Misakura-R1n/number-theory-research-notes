from fractions import Fraction as Q
from math import prod,gcd
from sympy import nextprime,isprime
from pathlib import Path
import json,random
pfx=(3,5,17,257,65537);B=prod(pfx);F=B+1;G=B*F;D=3
rng=random.Random(2)
def nprime(x):return int(nextprime(x-1))
def test(p,q):
    g=p-F;v=g*(q-F)-G
    if v<=0:return None
    r=1+Q(B*p*q-3,v)
    if r<=q:return None
    R=B*p*q*r; s=[*pfx,p,q,r];ts=[]
    for m in s:
        t=m
        while t<2*R:t*=m
        ts.append(t)
    w=[2*R/t for t in ts]
    sw=sum(w);pen=min((m-1)*z for m,z in zip(s,w))
    if not (sw<6<sw+pen):return None
    h=prod(Q(m,m-1)*(1-Q(1,t)) for m,t in zip(s,ts))
    if h<2 or any(h*(t-m)/(t-1)>=2 for m,t in zip(s,ts)):return None
    return dict(p=p,q=q,r_numerator=r.numerator,r_denominator=r.denominator,sum_w=float(sw),sum_w_plus_penalty=float(sw+pen),w=[float(x) for x in w],quota_h_minus_2=float((h-2)*R))
for i in range(30000):
    if i<5000:p=F+15;v=int(10**rng.uniform(16,19))
    else:p=nprime(F+int(10**rng.uniform(1,9.81)));v=int(10**rng.uniform(2,19))
    if 3%gcd(B*p,F*(p-1)):continue
    q=nprime(F+(G+v)//(p-F))
    if 3%gcd(B*p*q,F*(p-1)*(q-1)):continue
    result=test(p,q)
    if result:
        Path('rational-obstruction.json').write_text(json.dumps(result,indent=2)+'\n')
        print(result,'index',i);break
else:print('no point in tested controls')
