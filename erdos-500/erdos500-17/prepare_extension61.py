from itertools import combinations
from pathlib import Path
import os
import random
import sys

sys.path.insert(0,str(Path(os.environ["TEMP"])/"erdos500-graph-runtime"))
import igraph

here=Path(__file__).resolve().parent
files=here/"ext61"
files.mkdir(exist_ok=True)
ts=list(combinations(range(15),3))
for pi,h in enumerate((here/"maximum-chain/level-15.txt").read_text().split()):
    mask=int(h,16)
    edges={t for i,t in enumerate(ts) if mask>>i&1}
    assert len(edges)==275 and all(sum(v in t for t in edges)==55 for v in range(15))
    assert all(not all(t in edges for t in combinations(q,3)) for q in combinations(range(15),4))
    missing=[t for t in ts if t not in edges]
    graph=igraph.Graph(15+len(missing),[(v,15+i) for i,t in enumerate(missing) for v in t])
    gen=[tuple(g[:15]) for g in graph.automorphism_group(color=[0]*15+[1]*len(missing))]
    # Each lex restriction only uses verified genuine point permutations.
    perms={tuple(range(15))}
    frontier=list(perms)
    rng=random.Random(100+pi)
    while frontier and len(perms)<700:
        next_level=[]
        for p in frontier:
            for g in gen:
                q=tuple(p[g[v]] for v in range(15))
                if q not in perms:perms.add(q);next_level.append(q)
        rng.shuffle(next_level)
        frontier=next_level
    ordered=list(dict.fromkeys(gen+sorted(perms)))
    for p in ordered:
        assert set(p)==set(range(15))
        assert {tuple(sorted(p[v] for v in t)) for t in edges}==edges
    raw=[str(len(ordered))] + [" ".join(map(str,t)) for t in sorted(edges)] + [
        " ".join(map(str,p)) for p in ordered]
    (files/f"parent-{pi}.txt").write_text("\n".join(raw)+"\n",encoding="ascii")
    print(pi,len(ordered))
