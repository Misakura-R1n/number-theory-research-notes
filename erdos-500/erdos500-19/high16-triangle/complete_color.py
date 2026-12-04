"""Replay the linear certificate or solve the actual three-layer extension for a fixed coloring."""
import gzip
import json
import os
import sys
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import monotonic
from collections import Counter

sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos963-sat-runtime'))
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

ROOT=Path(__file__).resolve().parent
P=list(combinations(range(16),2))
T=list(combinations(range(16),3))
SCALE=65536

def replay(E,C,weight):
    w={};z=[0]*16
    for j,v in weight:
        assert isinstance(v,int) and v>0
        if j<len(E):
            assert j not in w and any(all(not (s>>x&1) for x in E[j]) for s in C)
            w[j]=v
        else:z[j-len(E)]=v
    value=dict.fromkeys(P,0)
    for j,v in w.items():
        for p in combinations(E[j],2):value[p]+=v
    assert all(value[u,v]<=SCALE+z[u]+z[v] for u,v in P)
    assert sum(w.values())-sum(z[x]*(sum(x in e for e in E)-57) for x in range(16))>34*SCALE

def formula(E,C,short_layer):
    pool=IDPool();clauses=[]
    color=[next(k for k,s in enumerate(C) if s>>x&1) for x in range(16)]
    F={p:pool.id(('f',p)) for p in P}
    for t in E:
        if len({color[x] for x in t})<3:clauses.append([F[p] for p in combinations(t,2)])
    def limit(lits,bound):
        clauses.extend(CardEnc.atmost(list(lits),bound,vpool=pool,encoding=EncType.seqcounter).clauses)
    limit(F.values(),34)
    for x in range(16):limit((F[p] for p in P if x in p),sum(x in e for e in E)-57)
    links=[]
    if short_layer is None:return clauses,links
    links=[{p:pool.id((k,p)) for p in P} for k in range(3)]
    for k,link in enumerate(links):
        for e in E:clauses.append([-link[p] for p in combinations(e,2)])
        # Any surplus old pairs of a realized layer can be dropped to the specified sizes.
        limit((-v for v in link.values()),120-(69-(k==short_layer)))
    for p in P:
        u,v=p;common=[]
        for k in range(3):
            i,j=[r for r in range(3) if r!=k]
            a,b=links[i][p],links[j][p]
            if k not in (color[u],color[v]):
                clauses.append([-a,-b]);continue
            belongs=pool.id(('common',p,k))
            clauses.extend([[-belongs,a],[-belongs,b],[-a,-b,belongs]])
            common.append(belongs)
        clauses.append([F[p]]+common)
    return clauses,links

def solve(E,C,short_layer,budget):
    clauses,links=formula(E,C,short_layer)
    with Cadical195(bootstrap_with=clauses) as solver:
        solver.conf_budget(budget);result=solver.solve_limited()
        if result is not True or not links:
            return result,solver.accum_stats()['conflicts'],None
        model=set(solver.get_model())
        H=set(E)|{(16,17,18)}
        for k,D in enumerate(links):
            take=sorted(p for p,v in D.items() if v in model)[:69-(k==short_layer)]
            H.update((*p,16+k) for p in take)
            i,j=[a+16 for a in range(3) if a!=k]
            H.update((x,i,j) for x in range(16) if not C[k]>>x&1)
        assert len(H)==574 and all(any(e not in H for e in combinations(q,3)) for q in combinations(range(19),4))
        return result,solver.accum_stats()['conflicts'],sorted(H)

def main(seed,label,budget):
    base=ROOT/'color-covers';src=base/f'{seed}-{label}.jsonl.gz'
    h=int((ROOT/'../../erdos500-17/level-16.txt').read_text().splitlines()[seed],16)
    E=[e for j,e in enumerate(T) if h>>j&1];stats=Counter();mass=Counter()
    out=base/f'{seed}-{label}-solve.jsonl';seen={}
    if out.is_file():
        for line in out.read_text().splitlines():
            x=json.loads(line);seen[tuple(x[:3])]=x[3]
    for item in gzip.open(src,'rt'):
        a,b,c,m,cert=json.loads(item);C=(a,b,c)
        if cert is not None:
            replay(E,C,cert);stats['linear']+=1;mass['linear']+=m;continue
        if C in seen and seen[C] in ('cover-unsat','actual-unsat'):
            stats[seen[C]]+=1;mass[seen[C]]+=m;continue
        t=monotonic();ans,used,_=solve(E,C,None,budget)
        if ans is False:
            verdict='cover-unsat';layers=[]
        else:
            verdict='actual-unsat';layers=[]
            for k in range(3):
                ok,nodes,H=solve(E,C,k,budget);layers.append([k,ok,nodes])
                if ok:
                    w=base/f'witness-19-{seed}-{a}-{b}-{k}.json';w.write_text(json.dumps(H))
                    print('independently verified 574 edges and all 3876 foursets',w,flush=True);verdict='real';break
                if ok is None:verdict='pending'
        row=[a,b,c,verdict,m,ans,used,layers,round(monotonic()-t,3)]
        with out.open('a') as f:f.write(json.dumps(row,separators=(',',':'))+'\n')
        stats[verdict]+=1;mass[verdict]+=m
        if verdict=='real':break
    print(seed,label,dict(stats),dict(mass),flush=True)

if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
