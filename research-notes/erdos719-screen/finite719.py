"""Finite counterexample search for Erdos 719. No platform interaction."""
import argparse
from functools import lru_cache
from itertools import combinations
from math import comb
import os
from pathlib import Path
import sys
import time



def cyclic_cover(n,s):
    """An explicit cyclic (n,s,s-1) covering, with exact verification."""
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import coo_matrix
    subsets = tuple(combinations(range(n),s))
    smaller = tuple(combinations(range(n),s-1))
    def orbit(b):
        return {tuple(sorted((x+i)%n for x in b)) for i in range(n)}
    def orbitize(ground):
        avail = set(ground)
        result = []
        while avail:
            b = min(avail)
            o = orbit(b)
            result.append(o)
            avail -= o
        return result
    bo = orbitize(subsets)
    so = orbitize(smaller)
    ids = {h:j for j,o in enumerate(so) for h in o}
    a,b = [],[]
    for i,blocks in enumerate(bo):
        for row in {ids[face] for face in combinations(next(iter(blocks)),s-1)}:
            a.append(row);b.append(i)
    M = coo_matrix((np.ones(len(a)),(a,b)),shape=(len(so),len(bo))).tocsc()
    res = milp(np.array([len(o) for o in bo]),integrality=np.ones(len(bo)),
               bounds=Bounds(0,1),constraints=LinearConstraint(M,1,np.inf),
               options={"time_limit":2})
    if res.x is None: return None
    selected = set().union(*(o for o,value in zip(bo,res.x) if value>0.5))
    assert {h for b in selected for h in combinations(b,s-1)} == set(smaller)
    return sorted(selected)


def sat_fixed_pair(n,r,t,C,overlap,budget):
    """Try |missing| <= C-r*t-1 and nu <= t, fixing two packable cliques.

    A SAT result refutes only if C <= the *true* dual covering number and
    the resulting link packing is independently checked. UNSAT at an upper
    bound on C safely eliminates the (n,r,t,overlap) case.
    """
    from pysat.solvers import Minicard
    edges = list(combinations(range(n),r))
    blocks = list(combinations(range(n),r+1))
    eids = {e:i+1 for i,e in enumerate(edges)}
    parts = [[eids[e] for e in combinations(b,r)] for b in blocks]
    masks = [sum(1<<(v-1) for v in p) for p in parts]
    bid = [len(edges)+1+i for i in range(len(blocks))]
    compatible = [sum(1<<j for j,b in enumerate(masks) if not a & b) for a in masks]
    A = blocks.index(tuple(range(r+1)))
    B = blocks.index(tuple(range(overlap))+tuple(range(r+1,2*(r+1)-overlap)))
    scope = (1<<len(blocks))-1

    def pack(avail, need):
        if need == 0: return []
        while avail.bit_count() >= need:
            bit=avail&-avail;avail^=bit
            i=bit.bit_length()-1
            sub=pack(avail & compatible[i],need-1)
            if sub is not None: return [i]+sub
        return None

    with Minicard() as solver:
        holes=C-r*t-1
        if holes<0:return "UNSAT",0,None
        solver.add_atmost([-v for v in eids.values()],holes)
        for y,shape in zip(bid,parts):
            solver.add_clause([-v for v in shape]+[y])
            for v in shape: solver.add_clause([-y,v])
        for b in (A,B):
            solver.add_clause([bid[b]])
        if t==2:
            active=[i for i in range(len(blocks)) if not ((compatible[A] & compatible[B])>>i&1)]
            for k in range(len(blocks)):
                if k not in active:solver.add_clause([-bid[k]])
            for off,i in enumerate(active):
                for q,j in enumerate(active[off+1:],off+1):
                    if not (compatible[i]>>j&1):continue
                    for k in active[q+1:]:
                        if (compatible[i]&compatible[j])>>k&1:
                            solver.add_clause([-bid[i],-bid[j],-bid[k]])
        started=time.monotonic();rounds=0
        while time.monotonic()-started<budget:
            solver.conf_budget(12000)
            status=solver.solve_limited()
            if status is None:continue
            if not status:return "UNSAT",rounds,None
            truth=set(v for v in solver.get_model() if v>0)
            prod=pack(sum(1<<i for i,b in enumerate(bid) if b in truth),t+1)
            if prod is None:
                h=[e for e,i in eids.items() if i in truth]
                return "SAT",rounds,h
            solver.add_clause([-bid[i] for i in prod]);rounds+=1
    return "BUDGET",rounds,None


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("n",type=int);ap.add_argument("r",type=int)
    ap.add_argument("--cover",type=int);ap.add_argument("--seconds",type=float,default=5)
    ap.add_argument("--sat",action="store_true");ap.add_argument("--t",type=int,nargs="+")
    q=ap.parse_args();n,r=q.n,q.r;s=n-r
    if q.cover is None:
        c=cyclic_cover(n,s)
        if c is None:sys.exit("no covering found within budget")
        C=len(c)
    else:C=q.cover
    gap=s*C-comb(n,r+1)
    cap=(gap-s)//(r*s-n) if r*s>n else 10**9
    print(n,r,"C",C,"redundancy",gap,"upper_t",cap,flush=True)
    if q.sat:
        for t in (q.t or range(2,cap+1)):
            for overlap in range(max(0,2*(r+1)-n),r):
                start=time.monotonic()
                state,rounds,h=sat_fixed_pair(n,r,t,C,overlap,q.seconds)
                print(t,overlap,state,rounds,round(time.monotonic()-start,3),h,flush=True)
