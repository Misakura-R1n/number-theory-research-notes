"""Complete, exact CRT expansion of a sparse residual; fresh classes may mix earlier primes."""
import argparse,json
from pathlib import Path
from random import Random
from math import lcm
from sympy import divisors,isprime
import numpy as np


def fill(R,ms,rng):
    # Select the largest residue fibre; random tie breaking creates independent trials.
    orig=R; pairs=[]
    for m in ms:
        if not len(R):break
        rs=R%m
        if m<4*len(R)+100:
            cnt=np.bincount(rs,minlength=m)
            top=np.flatnonzero(cnt==cnt.max())
        else:
            ids,cnt=np.unique(rs,return_counts=True)
            top=ids[cnt==cnt.max()]
        a=int(rng.choice(top))
        pairs.append((m,a));R=R[rs!=a]
    return R,pairs


def run(seed,qs,output,trials,limit,banned):
    rows=[tuple(map(int,t.split())) for t in Path(seed).read_text().splitlines()]
    L,b,count=rows[0];assert b in (0,1,2)
    if b==2:L*=2
    is_allowed=lambda m: m>=(4 if b==0 else 2) and isprime(m+1 if b==0 else 2*m+1)
    used=dict(rows[1:]);assert all(is_allowed(m) and m not in banned for m in used)
    covered=np.zeros(L,dtype=bool)
    for m,a in used.items():covered[a::m]=True
    R=np.flatnonzero(~covered);assert len(R)==count
    rng=Random(273369)
    stages=[]
    for q in qs:
        if len(R)*q>limit or L*q>2**62:break
        nxt=L*q
        ms=[d for d in divisors(nxt) if d not in used and d not in banned and is_allowed(d)]
        full=(R[:,None]+L*np.arange(q,dtype=np.int64)).ravel()
        best,pairs=None,None
        for k in range(trials):
            if k:
                order=sorted(ms,key=lambda m:m*rng.uniform(.55,1.65))
            else:order=ms
            leftover,c=fill(full,order,rng)
            if best is None or len(leftover)<len(best):best,pairs=leftover,c
        before=len(R); R=best
        exact=full
        for m,a in pairs:
            assert nxt%m==0 and m not in used and is_allowed(m)
            used[m]=a;exact=exact[exact%m!=a]
        assert np.array_equal(exact,R)
        print(f'L={nxt} q={q} old={before} lifted={len(full)} new={len(R)} classes={len(pairs)}',flush=True)
        stages.append(dict(q=q,period=nxt,before=before,lifted=len(full),after=len(R),classes=pairs))
        L=nxt
        Path(output).write_text(json.dumps(dict(seed=str(seed),stages=stages,remaining=len(R)),indent=2))
        if not len(R):break


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('seed');a.add_argument('output');a.add_argument('prime',type=int,nargs='+')
    a.add_argument('--trials',type=int,default=8);a.add_argument('--limit',type=int,default=700000);a.add_argument('--ban',type=int,nargs='*',default=[2])
    a.add_argument('--reserve-file',type=Path)
    o=a.parse_args();ban=set(o.ban)
    if o.reserve_file:ban.update(int(s.split()[0]) for s in o.reserve_file.read_text().splitlines() if s.strip())
    run(o.seed,o.prime,o.output,o.trials,o.limit,ban)
