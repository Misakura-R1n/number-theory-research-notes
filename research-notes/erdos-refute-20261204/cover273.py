"""Integer search for a finite distinct prime-minus-one cover by recursively substituting small covers."""
from collections import Counter
from itertools import count
from math import gcd,lcm,prod
from pathlib import Path
import argparse,json,random,time
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from sympy import divisors,isprime

HERE=Path(__file__).resolve().parent

def templates(num):
    rng=random.Random(41730); ts={}
    def save(res):
        weights=Counter(d for d,r in res); key=tuple(sorted(weights.items()))
        if key in ts:return
        period=lcm(*(d for d,r in res))
        assert all(any(x%d==r for d,r in res) for x in range(period))
        ts[key]=res
    for p in (2,3,5,7,11,13,17,19,23):save([(p,r) for r in range(p)])
    save([(2,0),(3,0),(4,1),(6,5),(12,7)])
    # The 360-period prime-minus-one cover allowing 2, from
    # idealombrer/erdos-273-covering-pm1, certificates/selfridge_360.out.
    save([(2,0),(4,1),(6,1),(10,7),(12,11),(18,9),(30,21),(36,15),
          (40,3),(60,15),(72,39),(180,39)])
    # Independent finite set-cover solve over the standard modulus-120 pool.
    save([(3,0),(4,3),(5,4),(6,2),(8,5),(10,8),(12,1),(15,10),
          (20,6),(24,17),(30,22),(40,29),(60,16),(120,5)])
    for period in (6,12,18,20,24,30,36,40,42,48,54,60,72,84,90,120):
        ds=list(divisors(period))[1:]; masks={(d,r):sum(1<<j for j in range(r,period,d)) for d in ds for r in range(d)}
        for k in range(num):
            avail={d:rng.choice((0,1,1,1,2,2,3,4)) for d in ds};skew=rng.uniform(-0.35,0.85); cost={d:rng.uniform(.6,1.6)*d**(-skew) for d in ds}; U=(1<<period)-1; sol=[]
            while U and len(sol)<30:
                opts=[]
                for d in ds:
                    if not avail[d]:continue
                    mul=cost[d]*rng.uniform(.85,1.15)
                    for r in range(d):
                        score=(U&masks[d,r]).bit_count()*mul
                        if score:opts.append((score,rng.random(),d,r))
                if not opts:break
                _,_,d,r=max(opts); U&=~masks[d,r];avail[d]-=1;sol.append((d,r))
            if U:continue
            # Greedy redundancy removal, each remaining congruence is necessary.
            cover=Counter(x for d,r in sol for x in range(r,period,d));rng.shuffle(sol); result=[]
            for d,r in sol:
                if all(cover[x]>1 for x in range(r,period,d)):
                    for x in range(r,period,d):cover[x]-=1
                else:result.append((d,r))
            save(result)
    return ts

def run(L,ts,solver_time,allow2=False):
    ds=list(divisors(L));cap={d:int(d>=(2 if allow2 else 4) and isprime(d+1)) for d in ds}; sizes={d:float(cap[d]) for d in ds}
    for d in ds:
        if not cap[d]:continue
        for g in divisors(d)[:-1]:sizes[g]+=g/d
    usable={d for d in ds if sizes[d]>=1-1e-9}; ids={d:i for i,d in enumerate(sorted(usable))}
    ts_by_mod={d:[] for d in usable};variables=[];row=[];col=[];val=[];upper=[]
    def var(d,recipe,entries,ub):
        i=len(variables); variables.append((d,recipe));upper.append(ub)
        for x,k in entries:row.append(ids[x]);col.append(i);val.append(k)
    # A finite residue tree obeys these integral flow equations. Exact backwards
    # pruning checks whether each single descendant can complete even with other
    # descendants' prime-modulus capacities made available again.
    reachable=set()
    for d in sorted(usable,reverse=True):
        if cap[d]:var(d,None,[(d,1)],1);reachable.add(d)
        if sizes[d]-cap[d]<1-1e-9:continue
        for key,res in ts.items():
            if all(d*r in reachable and c<=int(sizes[d*r]+1e-8) for r,c in key):
                var(d,res,[(d,1)]+[(d*r,-c) for r,c in key],int(sizes[d]+1e-8));ts_by_mod[d].append(res);reachable.add(d)
    summary=dict(L=L,divisors=len(ds),allowed=sum(cap.values()),mass=sizes[1],root_templates=len(ts_by_mod.get(1,())),reachable=len(reachable),variables=len(variables))
    if 1 not in reachable:summary['status']='recursive root unreachable';return summary
    N=len(variables);A=coo_matrix((val,(row,col)),shape=(len(ids),N)).tocsc();b=np.zeros(len(ids));b[ids[1]]=1
    start=time.monotonic(); result=milp(np.ones(N),integrality=np.ones(N),bounds=Bounds(np.zeros(N),upper),constraints=LinearConstraint(A,b,b),options={'time_limit':solver_time,'presolve':True})
    summary.update(status=result.message,seconds=round(time.monotonic()-start,3))
    if result.x is None:return summary
    counts=np.rint(result.x).astype(int);assert np.all(A@counts==b) and all(counts>=0) and all(counts<=upper)
    pool={1:[0]};leaves=[]
    for d in sorted(usable):
        for i,(base,rs) in enumerate(variables):
            if base!=d:continue
            for j in range(counts[i]):
                a=pool[d].pop()
                if rs is None:leaves.append((d,a));continue
                for r,z in rs:pool.setdefault(d*r,[]).append(a+d*z)
    assert all(not v for v in pool.values()) and len(leaves)==len({d for d,z in leaves}) and all(cap[d] for d,z in leaves)
    summary['witness']=leaves;return summary

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('limits',nargs='+',type=int);ap.add_argument('--random',type=int,default=300);ap.add_argument('--seconds',type=int,default=90);o=ap.parse_args()
    ts=templates(o.random);print('templates',len(ts),flush=True)
    test=run(360,ts,o.seconds,allow2=True)
    assert all(any(n%d==z for d,z in test['witness']) for n in range(360))
    (HERE/'cover273-positive-control.json').write_text(json.dumps(test,indent=2)+'\n')
    for L in o.limits:
        r=run(L,ts,o.seconds);print(r,flush=True);(HERE/f'cover273-{L}.json').write_text(json.dumps(r,indent=2)+'\n')
