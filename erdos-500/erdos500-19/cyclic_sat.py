"""A second orbit search. Encode the weight budget as a Boolean decision diagram."""
from functools import cache
from itertools import combinations
from pathlib import Path
from math import gcd
import argparse
import hashlib
import json
import os
import sys
from cyclic_orbits import orbit_model, predicted

sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos963-sat-runtime'))
from pysat.solvers import Solver


def search(sizes,mode,target,conflicts):
    orbits,clauses=orbit_model(sizes,mode)
    weights=[len(o) for o in orbits]
    order=sorted(range(len(weights)),key=lambda j:-weights[j])
    data=[tuple(j+1 for j in clause) for clause in clauses]
    true=len(weights)+1
    data.append((true,))
    next_id=true
    remaining=[0]*(len(order)+1)
    divisors=[0]*(len(order)+1)
    for i in range(len(order)-1,-1,-1):
        w=weights[order[i]]
        remaining[i]=remaining[i+1]+w
        divisors[i]=gcd(w,divisors[i+1])
    def node(i,b):
        if b<0:
            return -true
        if b>=remaining[i]:
            return true
        return constrained(i,b-b%divisors[i])
    @cache
    def constrained(i,b):
        nonlocal next_id
        j=order[i]
        keep=node(i+1,b)
        drop=node(i+1,b-weights[j])
        if keep==drop:
            return keep
        next_id+=1
        v=next_id
        data.extend([(-v,j+1,keep),(-v,-j-1,drop)])
        return v
    data.append((node(0,sum(weights)-target),))
    with Solver(name='cadical195',bootstrap_with=data) as s:
        s.conf_budget(conflicts)
        ok=s.solve_limited()
        out=dict(mode=mode,sizes=sizes,target=target,orbits=len(orbits),clauses=len(data),
                 answer='SAT' if ok else 'UNSAT' if ok is False else 'UNKNOWN',stats=s.accum_stats())
        if ok:
            model=set(s.get_model())
            H={t for j,o in enumerate(orbits) if -(j+1) in model for t in o}
            assert len(H)>=target and all(any(t not in H for t in combinations(q,3)) for q in combinations(range(sum(sizes)),4))
            out['witness']=sorted(H)
        return out


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode')
    p.add_argument('sizes',type=int,nargs='+')
    p.add_argument('--conflicts',type=int,default=100000)
    p.add_argument('--control',action='store_true')
    a=p.parse_args()
    target=predicted(sum(a.sizes))+int(not a.control)
    r=search(a.sizes,a.mode,target,a.conflicts)
    path=Path(__file__).with_name('local-trades')/('sat-'+a.mode+'-'+'-'.join(map(str,a.sizes))+'-t'+str(target)+'.json')
    path.write_text(json.dumps(r))
    print({k:v for k,v in r.items() if k!='witness'},flush=True)
