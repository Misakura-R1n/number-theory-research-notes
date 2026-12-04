"""Check prime-order actions on 19 points with vertex and two-vertex deletion constraints."""
from functools import cache
from itertools import combinations,permutations
from math import gcd
from pathlib import Path
import argparse
import json
from cyclic_sat import orbit_model,Solver


class Bounds:
    def __init__(self,orbits,clauses):
        self.true=len(orbits)+1
        self.top=self.true
        self.cnf=[(self.true,)]+[tuple(i+1 for i in c) for c in clauses]

    def at_most(self,terms,limit):
        terms=sorted(((v,w) for v,w in terms if w),key=lambda z:-z[1])
        tail=[0]*(len(terms)+1)
        divisor=[0]*(len(terms)+1)
        for i in range(len(terms)-1,-1,-1):
            w=terms[i][1]
            tail[i]=tail[i+1]+w
            divisor[i]=gcd(w,divisor[i+1])
        def access(i,n):
            if n<0:return -self.true
            if n>=tail[i]:return self.true
            return node(i,n-n%divisor[i])
        @cache
        def node(i,n):
            v,w=terms[i]
            no=access(i+1,n)
            yes=access(i+1,n-w)
            if no==yes:return no
            self.top+=1
            j=self.top
            self.cnf.extend([(-j,v,no),(-j,-v,yes)])
            return j
        self.cnf.append((access(0,limit),))
        node.cache_clear()


def fixed_graphs(points,target,p):
    triples=list(combinations(points,3))
    four=[set(combinations(q,3)) for q in combinations(points,4)]
    transforms=list(permutations(points))
    seen=set()
    for e in range(target%p,len(triples)+1,p):
        for t in combinations(triples,e):
            if t in seen:continue
            H=set(t)
            if any(z<=H for z in four):continue
            for perm in transforms:
                rel=dict(zip(points,perm))
                seen.add(tuple(sorted(tuple(sorted(rel[v] for v in x)) for x in H)))
            yield H


def run(p,k,total,conflicts,depth):
    f=19-p*k
    assert 0<=f<=6
    orbits,clauses=orbit_model([p]*k+[1]*f,'diag')
    pb=Bounds(orbits,clauses)
    terms=[(j+1,len(o)) for j,o in enumerate(orbits)]
    pb.at_most(terms,sum(w for _,w in terms)-total)
    pb.at_most([(-v,w) for v,w in terms],total)
    perm=[(v//p*p+(v+1)%p) if v<p*k else v for v in range(19)]
    seen=set()
    for size in range(1,depth+1):
        cap={1:485 if total>=574 else 486,2:405,3:335,4:275}[size]
        for delete in combinations(range(19),size):
            if delete in seen:continue
            z=delete
            while z not in seen:
                seen.add(z)
                z=tuple(sorted(perm[v] for v in z))
            U=set(delete)
            w=[(j+1,sum(any(v in U for v in t) for t in o)) for j,o in enumerate(orbits)]
            pb.at_most(w,sum(wt for _,wt in w)-total+cap)
            if size==1:
                count=1 if delete[0]>=p*k else p
                minimum=total-cap
                maximum=minimum+(3*total-19*minimum)//count
                pb.at_most([(-v,wt) for v,wt in w],maximum)
    fixed=list(range(k*p,19))
    rows=[]
    with Solver(name='cadical195',bootstrap_with=pb.cnf) as s:
        for B in fixed_graphs(fixed,total,p):
            assumptions=[-(j+1) if o[0] in B else j+1 for j,o in enumerate(orbits) if len(o)==1]
            s.conf_budget(conflicts)
            ok=s.solve_limited(assumptions=assumptions)
            r=dict(fixed=sorted(B),answer='SAT' if ok else 'UNSAT' if ok is False else 'UNKNOWN')
            if ok:
                model=set(s.get_model())
                H={t for j,o in enumerate(orbits) if -(j+1) in model for t in o}
                assert len(H)==total and all(any(t not in H for t in combinations(q,3)) for q in combinations(range(19),4))
                r['witness']=sorted(H)
            rows.append(r)
            if ok:break
    record=dict(p=p,cycles=k,target=total,depth=depth,conflicts=conflicts,clauses=len(pb.cnf),rows=rows)
    path=Path(__file__).with_name('local-trades')/f'action-{p}-{k}-{total}-d{depth}-c{conflicts}.json'
    path.write_text(json.dumps(record))
    print(p,k,total,len(pb.cnf),[r['answer'] for r in rows],flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for name in ('p','cycles','total','conflicts','depth'):ap.add_argument(name,type=int)
    args=ap.parse_args()
    run(args.p,args.cycles,args.total,args.conflicts,args.depth)
