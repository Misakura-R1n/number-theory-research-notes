"""Condition a finite no-2 cover on its exact least common multiple."""
from no2_project import possible
from fractions import Fraction as F
from sympy import divisors,factorint
from pathlib import Path
from math import lcm,gcd
from itertools import combinations
from functools import lru_cache
import argparse,json,sys
from probe import HERE,ROOT
sys.path.insert(0,str(ROOT))
from smooth273 import core_masks
@lru_cache(None)
def layers(L):return tuple((p,p**e) for p,e in factorint(L).items())
def top(weights,K):
    if K<0:return F(-1)
    return sum(sorted(weights,reverse=True)[:K],F())
def capped(scores,K,quotas,chosen):
    val=top(scores.values(),K)
    for p,e in quotas:
        need=p-sum(m%e==0 for m in chosen)
        if need<=0:continue
        high=[w for m,w in scores.items() if m%e==0];other=[w for m,w in scores.items() if m%e]
        if len(high)<need or K<need:return F(-1)
        hs=sorted(high,reverse=True)
        val=min(val,sum(hs[:need],F())+top(other+hs[need:],K-need))
    return val
def candidates(n,mods):
    survivors=[];total=0
    for L in divisors(lcm(*mods)):
        L=int(L);qa=layers(L);ms=[m for m in mods if L%m==0]
        if any(sum(m%e==0 for m in ms)<p for p,e in qa):continue
        if not ms:continue
        total+=1
        cap=capped({m:F(1,m) for m in ms},n,qa,())
        if cap>=1:survivors.append((L,ms,qa))
    return total,survivors
def run(n,B):
    mods=possible(n);total,ls=candidates(n,mods)
    print('lcm survivors',n,total,len(ls),flush=True)
    if B==0:return
    core=tuple(m for m in mods if B%m==0);store=core_masks(B,core)
    @lru_cache(None)
    def shape(x,g):
        c=max(sum((x>>i)&1 for i in range(r,B,g)) for r in range(g))
        return F(g*c,x.bit_count())
    worst=F(0);bad=[];cases=0
    for L,ms,qa in ls:
        here=tuple(m for m in core if L%m==0)
        tail=[m for m in ms if m not in here]
        for k in range(len(here)+1):
            for chosen in combinations(here,k):
                if any(sum(m%e==0 for m in chosen)+min(n-k,sum(m%e==0 for m in tail))<p for p,e in qa):continue
                for mask in store(chosen):
                    if not mask:raise ValueError('core covers')
                    cases+=1
                    vals={m:shape(mask,gcd(m,B))/m for m in tail}
                    cap=capped(vals,n-k,qa,chosen)
                    if cap>worst:worst=cap
                    if cap>=1:bad.append((L,chosen,mask,str(cap)))
    rec=dict(n=n,B=B,candidate_lcms=total,after_raw=len(ls),cases=cases,bound=str(worst),bad=bad)
    (HERE/f'lcm-no2-{n}-{B}.json').write_text(json.dumps(rec,separators=(',',':')),encoding='ascii')
    print('LCM',n,B,cases,float(worst),len(bad),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('ns',nargs='+',type=int);p.add_argument('--base',type=int,default=30)
    a=p.parse_args()
    for n in a.ns:run(n,a.base)
