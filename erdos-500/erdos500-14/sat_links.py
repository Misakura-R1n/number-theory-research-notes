"""Third route: SAT with automorphism orbits, keeping one 13-vertex child per orbit."""
import argparse
from collections import deque
from itertools import combinations
from pathlib import Path
import json
import time
import ladder
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool,CNF
from pysat.solvers import Solver


def enumerate_links(size,index):
    start=time.monotonic()
    old=size-1
    parent=int(Path(f"level-{old}.txt").read_text().split()[index],16)
    edge=ladder.triples(old,parent)
    pairs=ladder.comb(old,2)
    ids={p:i+1 for i,p in enumerate(pairs)}
    allids=list(ids.values())
    graph,color=ladder.point_graph(old,edge)
    perms=graph.automorphism_group(color=color)
    generators=[]
    for perm in perms:
        p=perm[:old]
        assert sorted(p)==list(range(old))
        assert {tuple(sorted(p[i] for i in t)) for t in edge}==set(edge)
        generators.append([ids[tuple(sorted((p[i],p[j])))] for i,j in pairs])
    e=len(edge);counts={};record=set()
    for d in range(len(pairs)+1):
        if e+d<ladder.required[size] or size*d>3*(e+d) or (size==14 and e+d!=221):continue
        pool=IDPool(start_from=len(pairs)+1);cnf=CNF()
        for t in edge:cnf.append([-ids[p] for p in combinations(t,2)])
        cnf.extend(CardEnc.equals(allids,d,vpool=pool,encoding=EncType.cardnetwrk).clauses)
        for i in range(old):
            k=d-sum(i in t for t in edge)
            if k>0:cnf.extend(CardEnc.atleast([j for p,j in ids.items() if i in p],k,vpool=pool,encoding=EncType.cardnetwrk).clauses)
        for g in generators:
            prev=None
            for x,y in zip(allids,g):
                if x==y:continue
                pref=[] if prev is None else [-prev]
                cnf.append(pref+[x,-y])
                nxt=pool.id()
                cnf.append(pref+[x,y,nxt]);cnf.append(pref+[-x,-y,nxt])
                prev=nxt
        totals=0;raw=0
        with Solver(name="cadical195",bootstrap_with=cnf) as solver:
            while solver.solve():
                on=frozenset(x for x in solver.get_model() if 0<x<=len(allids))
                orbit={on};queue=deque([on])
                while queue:
                    x=queue.popleft()
                    for g in generators:
                        other=frozenset(g[i-1] for i in x)
                        if other not in orbit:orbit.add(other);queue.append(other)
                for x in orbit:solver.add_clause([-i for i in x])
                totals+=1;raw+=len(orbit)
                record.add(ladder.canonical(size,edge+[(*pairs[i-1],old) for i in on]))
        counts[d]={"orbits":totals,"labeled":raw}
    stem=f"sat-{size}-{index}"
    Path(stem+".txt").write_text("".join(f"{x:x}\n" for x in sorted(record)))
    res=dict(n=size,base_index=index,base_edges=e,labeled_by_degree=counts,classes=len(record),seconds=round(time.monotonic()-start,2))
    Path(stem+".json").write_text(json.dumps(res))
    print(res,flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("n",type=int);a.add_argument("index",type=int)
    x=a.parse_args();enumerate_links(x.n,x.index)
