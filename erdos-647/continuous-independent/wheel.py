from math import isqrt
from collections import Counter
import json
from pathlib import Path
from check import B,L,H,RS,HERE

def factors(n):
    q=2; fac={}
    while q*q<=n:
        while n%q==0:
            fac[q]=fac.get(q,0)+1; n//=q
        q += 1
    if n>1:fac[n]=1
    return fac
def divisors(n):
    ans=[1]
    for q,e in factors(n).items():
        ans=[v*q**k for v in ans for k in range(e+1)]
    return sorted(ans)
def wheel():
    period=1;roots=[0];steps=[]
    for p in (2,2,2,3,3,5,7,11,13,17,19):
        N=period*p
        ds=divisors(N)
        allowed_limit={d:2*len(divisors(d))-3 for d in ds}
        assert all(allowed_limit[d]<d for d in ds)
        keep=[];excluded=[]
        for base in roots:
            for digit in range(p):
                r=base+period*digit
                for d in ds:
                    j=r%d
                    if 0<j<=allowed_limit[d]:
                        assert (r-j)%d==0 and L-j>d*d
                        excluded.append([r,d,j]); break
                else:
                    keep.append(r)
        keep.sort()
        steps.append(dict(prime=p,modulus=N,previous_count=len(roots),kept=keep,excluded=excluded))
        period=N;roots=keep
    assert period==B and roots==[r*360360 for r in RS]
    (HERE/'wheel-classes.json').write_text(json.dumps(steps,indent=1)+'\n',encoding='utf8')
    print([(s['modulus'],s['previous_count'],len(s['excluded']),len(s['kept'])) for s in steps])
if __name__=='__main__':wheel()
