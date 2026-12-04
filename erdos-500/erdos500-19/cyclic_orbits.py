"""Look for a full tetrahedron counterexample under prescribed within-block permutations."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import argparse

from local_trades import predicted


def generators(sizes, mode):
    blocks = []
    for s in sizes:
        start = sum(map(len, blocks))
        blocks.append(tuple(range(start, start+s)))
    perms = []
    def action(indices, multiplier=1, offset=0):
        p = list(range(sum(sizes)))
        for i in indices:
            b = blocks[i]
            for k, x in enumerate(b):
                p[x] = b[(multiplier*k + offset) % len(b)]
        perms.append(p)
    if mode.startswith('diag'):
        action(range(len(sizes)), offset=1)
    else:
        for i in range(len(sizes)):
            action([i], offset=1)
    for i, s in enumerate(sizes):
        if mode.endswith('affine'):
            for u in range(2,s):
                if gcd(u,s)==1:
                    action([i],multiplier=u)
        elif mode.endswith('mirror'):
            action([i],multiplier=-1)
    return perms


def orbit_model(sizes,mode):
    n=sum(sizes)
    perms=generators(sizes,mode)
    faces=list(combinations(range(n),3))
    seen={}
    orbits=[]
    for e in faces:
        if e in seen:
            continue
        orbit=[e]
        seen[e]=len(orbits)
        for f in orbit:
            for p in perms:
                g=tuple(sorted(p[v] for v in f))
                if g not in seen:
                    seen[g]=len(orbits)
                    orbit.append(g)
        orbits.append(orbit)
    clauses={frozenset(seen[f] for f in combinations(q,3)) for q in combinations(range(n),4)}
    small=set()
    for c in sorted(clauses,key=lambda a:(len(a), sorted(a))):
        if not any(frozenset(sub) in small for k in range(1,len(c)) for sub in combinations(c,k)):
            small.add(c)
    return orbits,sorted((tuple(sorted(c)) for c in small), key=lambda a:(len(a),a))


def solve(sizes,mode,target,limit):
    n=sum(sizes)
    orbits,clauses=orbit_model(sizes,mode)
    weights=[len(o) for o in orbits]
    costs=sum(weights)-target
    nodes=0
    class Cutoff(Exception):
        pass
    def dfs(live,budget,dropped):
        nonlocal nodes
        nodes+=1
        if nodes>limit:
            raise Cutoff
        if budget<0:
            return
        if not live:
            return dropped
        counts=Counter(j for c in live for j in c)
        cap=list(weights)
        order=sorted(live,key=lambda c:(-min(weights[j] for j in c)/len(c),len(c)))
        lower=0
        for c in order:
            value=min(cap[j] for j in c)
            if value:
                lower+=value
                if lower>budget:
                    return
                for j in c:
                    cap[j]-=value
        pivot=min(live,key=lambda c:(len([j for j in c if weights[j]<=budget]),len(c),-sum(counts[j] for j in c)))
        for j in sorted(pivot,key=lambda j:-counts[j]/weights[j]):
            if weights[j]<=budget:
                result=dfs([c for c in live if j not in c],budget-weights[j],dropped|{j})
                if result is not None:
                    return result
    try:
        missing=dfs(clauses,costs,set())
        answer='UNSAT' if missing is None else 'SAT'
    except Cutoff:
        answer='UNKNOWN'
    out=dict(sizes=list(sizes),mode=mode,target=target,nodes=nodes,orbits=len(orbits),constraints=len(clauses),answer=answer)
    if answer=='SAT':
        H={t for j,o in enumerate(orbits) if j not in missing for t in o}
        assert len(H)>=target and all(any(t not in H for t in combinations(q,3)) for q in combinations(range(n),4))
        out['witness']=sorted(H)
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode')
    p.add_argument('sizes',type=int,nargs='+')
    p.add_argument('--limit',type=int,default=50000)
    p.add_argument('--control',action='store_true')
    a=p.parse_args()
    t=predicted(sum(a.sizes))+(0 if a.control else 1)
    r=solve(a.sizes,a.mode,t,a.limit)
    dest=Path(__file__).with_name('local-trades')/('orbit-'+a.mode+'-'+'-'.join(map(str,a.sizes))+'-t'+str(t)+'.json')
    dest.write_text(json.dumps(r))
    print({k:v for k,v in r.items() if k!='witness'},flush=True)
