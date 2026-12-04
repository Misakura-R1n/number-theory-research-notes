"""Cover-preserving splits with arbitrary admissible divisor labels at the leaves."""
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
from math import lcm
from time import monotonic
import argparse,json,sys
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from sympy import isprime,divisors

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
from cover273 import templates

def read(p):return [tuple(map(int,s.split())) for s in p.read_text().splitlines() if s]

@lru_cache(None)
def admissible(m):
    return [int(d) for d in divisors(m) if d>1 and isprime(2*d+1)]

def solve(other,bound,second,seconds,nt,tag):
    actual=[read(ROOT/'witness-half-no2.txt'),read(ROOT/other)]
    initial=Counter(m for rows in actual for m,a in rows)
    rules=templates(nt)
    rule_rows=list(rules.values())
    if actual[1] not in rule_rows:rule_rows.append(actual[1])
    # Only finitely many distinct relative modulus multisets are needed here.
    filtered=[]
    for recipe in rule_rows:
        if len(recipe)>50:continue
        if max(d for d,a in recipe)>400:continue
        assert all(any(x%m==a for m,a in recipe) for x in range(lcm(*(m for m,a in recipe))))
        filtered.append(recipe)
    rr=filtered
    initial_split={m for m in initial if m<=bound}
    further={m*r for m in initial_split for rec in rr for r,a in rec if m*r<=second}
    split_at=sorted(initial_split|further)
    nodes=set(initial);keys=[];up=[];cost=[];inc=[];resources=set()
    for m in split_at:
        for j,rec in enumerate(rr):
            cs=Counter(m*r for r,a in rec)
            if any(len(admissible(k))<v for k,v in cs.items()):continue
            keys.append(('split',m,j));up.append(2);cost.append(.000002*len(rec))
            inc.append({**{('need',x):-n for x,n in cs.items()},('need',m):1})
            nodes.add(m);nodes.update(cs)
    for m in sorted(nodes):
        for d in admissible(m):
            keys.append(('use',m,d));up.append(2);cost.append(.000001)
            resources.add(d);inc.append({('need',m):1,('cap',d):1})
    for d,k in initial.items():
        if k<=1:continue
        keys.append(('duplicate',d,0));up.append(1);cost.append(1);inc.append({('cap',d):-1})
    rowid={('need',m):i for i,m in enumerate(sorted(nodes))}
    rowid.update({('cap',d):len(nodes)+i for i,d in enumerate(sorted(resources))})
    v=[];r=[];c=[]
    for i,h in enumerate(inc):
        for k,a in h.items():r.append(rowid[k]);c.append(i);v.append(a)
    A=coo_matrix((v,(r,c)),shape=(len(rowid),len(keys))).tocsc()
    rhs=[initial.get(m,0) for m in sorted(nodes)]
    low=np.array(rhs+[0]*len(resources));high=np.array(rhs+[1]*len(resources))
    print('model',len(rr),len(split_at),len(nodes),len(keys),len(resources),flush=True)
    out=milp(cost,integrality=np.ones(len(keys)),bounds=Bounds(np.zeros(len(keys)),up),
             constraints=LinearConstraint(A,low,high),options={'time_limit':seconds,'mip_rel_gap':0.0001,'threads':1})
    record=dict(source=other,bound=bound,second=second,rules=len(rr),variables=len(keys),original_conflicts=sum(initial.values())-len(initial),
                status=out.message,lower_bound=getattr(out,'mip_dual_bound',None))
    if out.x is not None:
        xx=np.rint(out.x).astype(int);assert np.all(A@xx>=low) and np.all(A@xx<=high) and np.all(xx>=0) and np.all(xx<=up)
        bags=defaultdict(list);output=[[],[]];proof=[]
        for k,src in enumerate(actual):
            for m,a in src:bags[m].append((k,a))
        chosen=defaultdict(list)
        for k,n in zip(keys,xx):
            typ,m,z=k
            if n and typ!='duplicate':chosen[m].extend([(typ,z)]*int(n))
        for m in sorted(nodes):
            assert len(bags[m])==len(chosen[m])
            for (side,a),(act,q) in zip(bags[m],chosen[m]):
                if act=='split':
                    children=[(m*r,(a+m*b)%(m*r)) for r,b in rr[q]]
                    proof.append([side,m,a,'split',rr[q]])
                    for t,b in children:bags[t].append((side,b))
                else:
                    assert m%q==0 and q>1 and isprime(2*q+1)
                    output[side].append((q,a%q))
                    if q!=m:proof.append([side,m,a,'divisor',q])
        labels=Counter(d for side in output for d,a in side)
        remaining=sorted(d for d,k in labels.items() if k>1)
        record.update(remaining=remaining,conflicts=len(remaining),classes=[sorted(s) for s in output],proof=proof)
    path=HERE/f'{tag}.json'
    path.write_text(json.dumps(record,separators=(',',':')),encoding='utf8')
    print({k:v for k,v in record.items() if k not in ('classes','proof')},flush=True)
    return record
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tag');p.add_argument('--other',default='checked-half-no3-5040.txt')
    p.add_argument('--bound',type=int,default=64);p.add_argument('--second',type=int,default=0)
    p.add_argument('--seconds',type=int,default=35);p.add_argument('--random',type=int,default=0)
    a=p.parse_args();solve(a.other,a.bound,a.second,a.seconds,a.random,a.tag)
