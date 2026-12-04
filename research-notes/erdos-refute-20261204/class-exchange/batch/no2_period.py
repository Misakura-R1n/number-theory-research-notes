"""Finite period, compulsory prime-power layers, and certified projection weights."""
from itertools import combinations
from functools import cache
from math import gcd,lcm,prod
from fractions import Fraction as F
from pathlib import Path
from sympy import divisors,factorint
import argparse,json,sys
import numpy as np
from no2_lcm import candidates,top
from no2_project import possible
from probe import HERE,ROOT
sys.path.insert(0,str(ROOT))
from smooth273 import core_masks,find_sieves,prime_part

SCALE=10**8

def largest(a,k):
    if k<=0:return np.zeros(a.shape[0],dtype=np.int64)
    if k>=a.shape[1]:return a.sum(axis=1)
    return np.partition(a,-k,axis=1)[:,-k:].sum(axis=1)

def run(n,B,previous=0):
    allmods=possible(n);total,ls=candidates(n,allmods)
    if previous:
        pre=json.loads((HERE/f'period-no2-{n}-{previous}.json').read_text());targets={r[0] for r in pre['bad']};ls=[c for c in ls if c[0] in targets]
    core=tuple(m for m in allmods if B%m==0);masks=core_masks(B,core)
    groups=sorted({gcd(m,B) for m in allmods});ng=len(groups)
    file=HERE/f'mass-no2-{n}-{B}-lp.json'
    tuned=json.loads(file.read_text())['tuned'] if file.exists() else {}
    @cache
    def ratios(mask,w):
        pos=[x for x in range(B) if mask>>x&1]
        if not w:w=(1,)*len(pos)
        return tuple(F(g*max(sum(v for x,v in zip(pos,w) if x%g==r) for r in range(g)),sum(w)) for g in groups)
    @cache
    def allrat(chosen):
        xx=list(masks(chosen));test=[ratios(x,()) for x in xx];indices=list(range(len(xx)))
        for i,x in enumerate(xx):
            record=tuned.get(f'{len(chosen)}-{x}')
            if record:
                test.append(ratios(x,tuple(record)));indices.append(i)
        return xx,test,np.array(indices)
    @cache
    def columns(chosen,m,f):
        s=groups.index(gcd(m,B));out=[]
        for rr in allrat(chosen)[1]:
            val=rr[s]*f*SCALE/m
            out.append(-(-val.numerator//val.denominator))
        return out
    worst=-1;bad=[];count=0
    for L,ms,qa in ls:
        here=tuple(m for m in core if L%m==0)
        tail=[m for m in ms if m not in here]
        sieves=find_sieves(set(tail),[p for p,e in reversed(qa) if B%p])
        dead={m for ms2 in sieves.values() for m in ms2}
        penalty={p:1/(1-sum(F(1,prime_part(m,p)) for m in ms2)) for p,ms2 in sieves.items()}
        weights=[{m:F(1) for m in tail}]
        if dead:weights.append({m:F() if m in dead else prod(v for p,v in penalty.items() if not m%p) for m in tail})
        for k in range(len(here)+1):
            for chosen in combinations(here,k):
                req=[(p-sum(m%e==0 for m in chosen),np.array([m%e==0 for m in tail])) for p,e in qa]
                if any(h>min(n-k,np.sum(layer)) for h,layer in req):continue
                xx,test,idx=allrat(chosen);count+=len(xx)
                upper=np.full(len(test),10**13,dtype=np.int64)
                for weight in weights:
                    a=np.asarray([columns(chosen,m,weight[m]) for m in tail],dtype=np.int64).T if tail else np.empty((len(test),0),dtype=np.int64)
                    y=largest(a,n-k)
                    for h,layer in req:
                        if h<=0:continue
                        high=np.sort(a[:,layer],axis=1)[:,::-1]
                        y=np.minimum(y,high[:,:h].sum(axis=1)+largest(np.concatenate([a[:,~layer],high[:,h:]],axis=1),n-k-h))
                    upper=np.minimum(upper,y)
                z=upper[:len(xx)].copy();np.minimum.at(z,idx,upper)
                worst=max(worst,int(z.max()))
                for i in np.flatnonzero(z>=SCALE):bad.append((L,chosen,xx[i],int(z[i])))
    out=dict(n=n,B=B,previous=previous,denominator=SCALE,total=total,after_raw=len(ls),cases=count,worst=worst,bad=bad)
    (HERE/f'period-no2-{n}-{B}.json').write_text(json.dumps(out,separators=(',',':')),encoding='ascii')
    print('PERIOD',n,B,len(ls),count,worst,len(bad),len({r[0] for r in bad}),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('ns',nargs='+',type=int);p.add_argument('--base',type=int,default=30);p.add_argument('--from-base',type=int,default=0);a=p.parse_args()
    for n in a.ns:run(n,a.base,a.from_base)
