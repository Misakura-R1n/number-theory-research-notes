"""Deterministic SAT search over arbitrary changes of a chosen radius around Turan's graph."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import os
import sys
import threading
import time

sys.path.insert(0,str(Path(os.environ["TEMP"])/"erdos963-sat-runtime"))
from pysat.solvers import Solver


def run(n, radius, gain, conflict_limit, anchors_limit):
    colors = [c for c,s in enumerate((n//3,(n+1)//3,(n+2)//3)) for _ in range(s)]
    triples = list(combinations(range(n),3))
    ids = {t:i+1 for i,t in enumerate(triples)}
    old = set()
    for t in triples:
        counts = Counter(colors[v] for v in t)
        if len(counts) == 3 or any(counts[c]==2 and counts[(c+1)%3] == 1 for c in range(3)):
            old.add(t)
    missing = set(triples)-old
    anchors = {}
    for t in sorted(missing):
        anchors.setdefault(tuple(colors[v] for v in t),t)
    tetra = [tuple(combinations(q,3)) for q in combinations(range(n),4)]
    # Positive variable = triple present. Every quadruple has a missing triple.
    clauses = [[-ids[t] for t in q] for q in tetra]
    minimum_degree = len(old)+gain-({16:275,17:338}[n])
    known_old_opt = [ids[t] if t in old else -ids[t] for t in triples]
    results = []
    for anchor in anchors.values():
        witnesses = [tuple(e for e in q if e != anchor) for q in tetra
                     if anchor in q and all(e == anchor or e in old for e in q)]
        if len(witnesses)>radius:
            continue
        # Exercise the orbit with all destroyed old edges on the same pair of
        # anchor vertices. The remaining deletions may occur anywhere.
        for pair in combinations(anchor,2):
            forced = [next(t for t in q if set(pair).issubset(t)) for q in witnesses]
            start = time.monotonic()
            with Solver(name="mc",bootstrap_with=clauses) as sat:
                sat.add_atmost([-ids[t] for t in sorted(old)],radius)
                sat.add_atmost([-ids[t] for t in sorted(missing)],len(missing)-radius-gain)
                for i in range(n):
                    inc = [-ids[t] for t in triples if i in t]
                    sat.add_atmost(inc,len(inc)-minimum_degree)
                sat.set_phases(known_old_opt)
                sat.conf_budget(conflict_limit)
                timer=threading.Timer(4,sat.interrupt)
                timer.start()
                try:
                    answer=sat.solve_limited(assumptions=[ids[anchor]]+[-ids[t] for t in forced],
                                             expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                record=dict(n=n,radius=radius,gain=gain,anchor=anchor,pair=pair,
                            answer=answer,conflicts=sat.accum_stats()["conflicts"],
                            seconds=round(time.monotonic()-start,3))
                if answer:
                    positive={p for p in sat.get_model() if p>0}
                    got={t for t,i in ids.items() if i in positive}
                    assert len(got)>=len(old)+gain
                    assert len(old-got)<=radius and len(got-old)>=radius+gain
                    assert all(not all(t in got for t in q) for q in tetra)
                    record["delete"]=sorted(old-got); record["add"]=sorted(got-old)
                results.append(record)
            print({k:v for k,v in record.items() if k not in ("delete","add")},flush=True)
            if answer or len(results)>=anchors_limit:return results
    return results


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("n",type=int,choices=(16,17));parser.add_argument("radius",type=int)
    parser.add_argument("--gain",type=int,default=1)
    parser.add_argument("--conflicts",type=int,default=3000)
    parser.add_argument("--samples",type=int,default=3)
    args=parser.parse_args()
    data=run(args.n,args.radius,args.gain,args.conflicts,args.samples)
    Path(f"exchange-sat-{args.n}-{args.radius}-{args.gain}.json").write_text(json.dumps(data),encoding="utf8")
