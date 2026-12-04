"""Can a tetrahedron-free 221-edge triple system extend a fixed Turan seed?"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(os.environ["TEMP"]) / "erdos963-sat-runtime"))
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def base_edges(size):
    widths = [size//3,(size+1)//3,(size+2)//3]
    parts = [j for j,w in enumerate(widths) for _ in range(w)]
    edges = set()
    for edge in combinations(range(size),3):
        labels = Counter(parts[i] for i in edge)
        if len(labels)==3 or any(labels[r]==2 and labels[(r+1)%3]==1 for r in range(3)):
            edges.add(edge)
    return parts, edges


def search(size, target, budget, proof):
    start=time.monotonic()
    parts, base=base_edges(size)
    vertices=range(14)
    all_edges=list(combinations(vertices,3))
    names=IDPool()
    free={tri:names.id(tri) for tri in all_edges if tri[-1]>=size}
    cnf=CNF()
    for quad in combinations(vertices,4):
        possible=list(combinations(quad,3))
        if all(tri in base or tri in free for tri in possible):
            cnf.append([-free[tri] for tri in possible if tri in free])

    def at_least(values,b):
        if b>0:
            cnf.extend(CardEnc.atleast(values,b,vpool=names,encoding=EncType.cardnetwrk).clauses)

    at_least(list(free.values()),target-len(base))
    # Zou's ex(13)=174: each vertex degree in a 221-edge candidate is at least 47.
    for v in vertices:
        at_least([x for tri,x in free.items() if v in tri],target-174-sum(v in tri for tri in base))

    # In each base part, and among new vertices, impose lex maximality against
    # every adjacent transposition. Exactly invariant fixed seeds are preserved.
    colors = parts+[3]*(14-size)
    for v in range(13):
        if colors[v]!=colors[v+1]:
            continue
        eqprefix=None
        for tri,x in free.items():
            twin=tuple(sorted((v+1 if a==v else v if a==v+1 else a) for a in tri))
            if tri>=twin:
                continue
            y=free[twin]
            pref=[] if eqprefix is None else [-eqprefix]
            cnf.append(pref+[x,-y])
            nxt=names.id(("prefix",v,tri))
            cnf.append(pref+[x,y,nxt])
            cnf.append(pref+[-x,-y,nxt])
            eqprefix=nxt
    name=f"extend-{size}-{target}"
    text=cnf.to_dimacs()
    with Solver(name="g4",bootstrap_with=cnf,with_proof=proof) as solver:
        solver.conf_budget(budget)
        answer=solver.solve_limited()
        stats=solver.accum_stats()
        edges=None
        if answer:
            pos={x for x in solver.get_model() if x>0}
            edges=sorted(base|{tri for tri,x in free.items() if x in pos})
            eset=set(edges)
            assert len(edges)>=target and all(not all(t in eset for t in combinations(q,3))
                                              for q in combinations(vertices,4))
        if answer is False and proof:
            Path(name+".cnf").write_text(text,encoding="ascii")
            Path(name+".drat").write_text("\n".join(solver.get_proof())+"\n",encoding="ascii")
    record=dict(base_size=size,base_edges=len(base),target=target,free=len(free),answer=answer,
                stats=stats,wall=round(time.monotonic()-start,3),sha=sha256(text.encode()).hexdigest(),
                witness=edges)
    Path(name+".json").write_text(json.dumps(record),encoding="utf8")
    print({k:v for k,v in record.items() if k!="witness"},flush=True)


if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("size",type=int)
    args.add_argument("target",type=int)
    args.add_argument("--budget",type=int,default=100000)
    args.add_argument("--proof",action="store_true")
    opt=args.parse_args()
    search(opt.size,opt.target,opt.budget,opt.proof)
