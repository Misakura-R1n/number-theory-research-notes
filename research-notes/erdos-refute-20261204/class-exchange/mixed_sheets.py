"""Repair the private residue classes of one shared half-modulus through successive CRT sheets."""
from pathlib import Path
from math import lcm,isqrt
import json,argparse,sys
import numpy as np
from sympy import divisors,isprime
from functools import lru_cache
from exchange import ROOT,HERE,Universe
sys.path.insert(0,str(ROOT))
from lift273 import fill

@lru_cache(None)
def eligible(T):return [int(d) for d in divisors(T) if d>1 and isprime(2*d+1)]

def go(source,target,tag,trials,limit):
    A={tuple(map(int,x.split())) for x in (HERE/'thin-001.txt').read_text().splitlines()}
    B=dict(tuple(map(int,x.split())) for x in (ROOT/source).read_text().splitlines())
    T=lcm(*B)
    for m in target:del B[m]
    banned={d for d,a in A}|set(B)|set(target)
    E=np.array([x for x in range(T) if all(x%d!=a for d,a in B.items())],dtype=np.int64)
    print('private',len(E),T,flush=True)
    initial=len(E)
    rng=np.random.default_rng(20261205)
    start=(T,E,[],[],set())
    beam=[start];best=start
    axes=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
    for step in range(9):
        candidates={}
        for old,U,pairs,chain,local in beam:
            for q in axes:
                L=old*q
                if L>2**61 or len(U)*q>limit:continue
                if chain.count(q)>=3 or (chain and q>13 and q in chain):continue
                fresh=[d for d in eligible(L) if d not in banned and d not in local]
                if not fresh:continue
                X=(U[:,None]+old*np.arange(q,dtype=np.int64)).ravel()
                top=None
                for k in range(trials):
                    ds=fresh if not k else sorted(fresh,key=lambda d:d*rng.uniform(.4,2.3))
                    remain,added=fill(X,ds,rng)
                    if top is None or len(remain)<len(top[0]):top=remain,added
                rest,items=top;pp=pairs+items
                new=(L,rest,pp,chain+[q],local|{d for d,a in items})
                if len(rest)==0:
                    assert len(set(d for d,a in pp))==len(pp) and all(d not in banned for d,a in pp)
                    c=dict(B);c.update(pp)
                    y=Universe(list(c.items()));y.close()
                    rec=dict(source=source,target=target,initial=initial,chain=new[3],new_classes=pp,remaining=0)
                    (HERE/f'{tag}.json').write_text(json.dumps(rec,indent=2),encoding='utf8')
                    print('REPAIRED',tag,len(pp),new[3],flush=True);return
                if len(rest)/L<len(best[1])/best[0]:best=new
                if L not in candidates or len(rest)<len(candidates[L][1]):candidates[L]=new
        if not candidates:break
        by_size=sorted(candidates.values(),key=lambda z:len(z[1]))
        by_ratio=sorted(candidates.values(),key=lambda z:len(z[1])/z[0])
        beam=by_size[:2]+[x for x in by_ratio if all(x[0]!=y[0] for y in by_size[:2])][:2]
        print('beam',target,step,[(z[3],len(z[1]),round(z[0]/len(z[1]))) for z in beam],flush=True)
        z=best
        rec=dict(source=source,target=target,original_T=T,initial=initial,period=z[0],chain=z[3],new_classes=z[2],remaining=len(z[1]))
        (HERE/f'{tag}.json').write_text(json.dumps(rec,separators=(',',':')),encoding='utf8')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('tag');ap.add_argument('target',nargs='+',type=int)
    ap.add_argument('--source',default='checked-half-no3-5040.txt');ap.add_argument('--trials',type=int,default=2)
    ap.add_argument('--limit',type=int,default=15000)
    a=ap.parse_args();go(a.source,a.target,a.tag,a.trials,a.limit)
