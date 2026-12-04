from math import gcd,isqrt
from pathlib import Path
from functools import lru_cache
import json,time
HERE=Path(__file__).resolve().parent;B=116396280;BASE=360360;cap=isqrt(10**22-202)
rs=[x['r'] for x in json.loads((HERE.parent/'extended-profiles.json').read_text())['rows']]
@lru_cache(None)
def divisors(n):
    ds=[1]
    for p in (2,3,5,7,11,13,17,19):
        e=0
        while n%p==0:e+=1;n//=p
        ds=[d*p**j for j in range(e+1) for d in ds]
    assert n==1;return ds
@lru_cache(None)
def best(n):
    ds=divisors(n)
    if n<=cap:return n,len(ds)
    d=max((a for a in ds if a<=cap),key=lambda a:len(divisors(a)))
    return d,len(divisors(d))
old={r:list(map(int,(HERE.parent/f'full-{r}.txt').read_text().split())) for r in rs}
results=[]; prev={r:list(range(1)) for r in rs};last=1
for W in (2,4,8,24,120,840,1680,3360,6720,20160,60480):
    Q=W*B; ok={};masks={}
    for r in rs:
        a=BASE*r
        rem=[]
        for s in prev[r]:
            for t in range(s,W,last):
                h=a+B*t
                for j in range(1,201):
                    d,k=best(gcd(h-j,Q))
                    if 2*k>j+2:break
                else:rem.append(t)
        ok[r]=rem
        if W in (6720,20160,60480):
            eligible=set(rem);period=W//gcd(W,64)
            masks[r]=[f'{sum(1<<k for k in range(64) if (64*i+k)%W in eligible):016x}' for i in range(period)]
    if masks:(HERE/f'smooth-masks-{W}.json').write_text(json.dumps(masks,separators=(',',':'))+'\n',encoding='ascii')
    survivors=0
    for r in rs:
        elig=set(ok[r]);survivors+=sum(t%W in elig for t in old[r])
    retained=sum(map(len,ok.values()))
    row=dict(W=W,period64=W//gcd(W,64),input_classes=len(rs)*W,retained_classes=retained,fraction=retained/(41*W),old_j13_remaining=survivors)
    results.append(row);print(row,flush=True)
    prev,last=ok,W
(HERE/'smooth-large-summary.json').write_text(json.dumps(results,indent=2)+'\n')
