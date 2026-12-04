"""Choose each next CRT period from observed uncovered residues; reject reserved moduli."""
from argparse import ArgumentParser
from functools import cache
from math import gcd,log
from pathlib import Path
from random import Random
import json
import numpy as np
from sympy import divisors,isprime
from lift273 import fill


@cache
def allowed(n):
    return tuple(d for d in divisors(n) if d>=2 and isprime(2*d+1))


def initial(path,ban):
    rows=[tuple(map(int,s.split())) for s in path.read_text().splitlines()]
    L,mode,count=rows[0]
    assert mode in (1,2)
    if mode==2:L*=2
    used=dict(rows[1:])
    hit=np.zeros(L,dtype=bool)
    for m,r in used.items():
        assert m not in ban and m in allowed(L) and 0<=r<m
        hit[r::m]=True
    holes=np.flatnonzero(~hit)
    assert len(holes)==count and len(used)==len(rows)-1
    seed=path.with_name(path.stem+'-normalized.txt')
    seed.write_text(f'{L} 1 {count}\n'+''.join(f'{m} {r}\n' for m,r in used.items()))
    return L,holes,used,seed


def solve(path,ban,depth,width,limit,seedval):
    L0,R0,initial_used,seed=initial(path,ban)
    rng=Random(seedval)
    # The used set is recovered from the seed and preceding accepted stages.
    states=[(L0,R0,initial_used,[])]
    stats=[]
    for step in range(depth):
        choices=[]
        for L,R,old,history in states:
            @cache
            def max_hits(d):
                v=R%d
                if d<4*len(R)+100:
                    return int(np.bincount(v).max())
                return int(np.unique(v,return_counts=True)[1].max())
            trials=[]
            for q in (2,3,5,7,11,13,17,19,23,29,31):
                N=L*q
                if N>=2**62 or len(R)*q>limit:continue
                ms=[m for m in allowed(N) if m not in old and m not in ban]
                if not ms:continue
                max_removed=sum((q if L%m==0 else 1)*max_hits(gcd(m,L)) for m in ms)
                size=q*len(R)
                trials.append((min(1.,max_removed/size),q,N,ms))
            # At most five exact greedy trials per incoming state, including the
            # smallest feasible factor so a short-period alternative stays available.
            trials.sort(key=lambda z:(-z[0],z[1]))
            selected=trials[:4]
            if trials:
                cheapest=min(trials,key=lambda z:z[1])
                if cheapest not in selected:selected.append(cheapest)
            for optimistic,q,N,ms in selected:
                lifted=(R[:,None]+L*np.arange(q,dtype=np.int64)).ravel()
                left,pairs=fill(lifted,ms,rng)
                if len(left)<20000:
                    alt=sorted(ms,key=lambda m:m*rng.uniform(.78,1.32))
                    other,ps=fill(lifted,alt,rng)
                    if len(other)<len(left):left,pairs=other,ps
                recap=dict(q=q,period=N,before=len(R),lifted=len(lifted),after=len(left),classes=pairs)
                new_history=history+[recap]
                if not len(left):
                    result=dict(seed=seed.name,reserved=sorted(ban),stages=new_history,remaining=0)
                    dest=path.with_name(path.stem+f'-full-{seedval}.json')
                    dest.write_text(json.dumps(result))
                    print('complete',dest.name,len(old)+len(pairs),[x['q'] for x in new_history],flush=True)
                    return
                choices.append((N,left,old|dict(pairs),new_history))
        if not choices:break
        score=lambda s:log(len(s[1]))-.56*log(s[0]/L0)
        choices.sort(key=score)
        states=[];seen=set()
        for state in choices:
            if state[0] not in seen:
                states.append(state);seen.add(state[0])
            if len(states)==width:break
        if width>=2:
            dense=min(choices,key=lambda s:len(s[1])/s[0])
            if dense[0] not in seen:states[-1]=dense
        stats.append([(s[0],len(s[1]),[z['q'] for z in s[3]]) for s in states])
        print('depth',step+1,stats[-1],flush=True)
    (path.with_name(path.stem+f'-search-{seedval}.json')).write_text(json.dumps(stats))


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('seed',type=Path);p.add_argument('--ban',type=int,nargs='*',default=[])
    p.add_argument('--depth',type=int,default=9);p.add_argument('--width',type=int,default=2)
    p.add_argument('--limit',type=int,default=170000);p.add_argument('--rng',type=int,default=42563)
    a=p.parse_args()
    solve(a.seed,set(a.ban),a.depth,a.width,a.limit,a.rng)
