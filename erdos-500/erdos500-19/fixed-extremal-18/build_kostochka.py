"""Kostochka's 3k family as Frohmader Constructions 2.1/2.3/2.7."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import os
import sys

sys.path.insert(0,str(Path(os.environ["TEMP"])/"erdos500-graph-runtime"))
import igraph

HERE=Path(__file__).resolve().parent

def present(t,colors):
    cols=[v%3 for v in t]
    if len(set(cols))==3:return True
    if len(set(cols))==1:return colors[t[2]//3]!=colors[t[1]//3]
    pair_col=next(x for x in cols if cols.count(x)==2)
    pair=sorted(v for v in t if v%3==pair_col)
    lone=next(v for v in t if v%3!=pair_col)
    right=(lone%3)==(pair_col+1)%3
    high=colors[pair[1]//3]
    if (right and high=='R') or (not right and high=='B'):return False
    if pair[1]<lone and ((right and high=='B' and colors[lone//3]=='R') or
                          (not right and high=='R' and colors[lone//3]=='B')):return False
    return True

def build(k):
    n=3*k
    triples=list(combinations(range(n),3))
    catalog=[]
    for internal in product("RB",repeat=k-2):
        colors="R"+"".join(internal)+"R"
        edges={t for t in triples if present(t,colors)}
        assert len(edges)==(5*k**3-3*k**2)//2
        assert all(not all(t in edges for t in combinations(q,3)) for q in combinations(range(n),4))
        assert all(sum(i in t for t in edges)==len(edges)*3//n for i in range(n))
        missing=[t for t in triples if t not in edges]
        g=igraph.Graph(n+len(missing),[(v,n+i) for i,t in enumerate(missing) for v in t])
        col=[0]*n+[1]*len(missing)
        p=g.canonical_permutation(color=col)[:n]
        lab={v:i for i,v in enumerate(p)}
        canonical={tuple(sorted(lab[v] for v in t)) for t in edges}
        mask=sum(1<<i for i,t in enumerate(triples) if t in edges)
        key=sum(1<<i for i,t in enumerate(triples) if t in canonical)
        auto=[g[:n] for g in g.automorphism_group(color=col)]
        assert all({tuple(sorted(p[v] for v in t)) for t in edges}==edges for p in auto)
        catalog.append(dict(rows_bottom_to_top=colors, mask=format(mask,"x"),canonical=format(key,"x"),auto=auto))
    assert len({x["canonical"] for x in catalog})==2**(k-2)
    # Prove distinctness directly by an isomorphism invariant, when it suffices.
    def inv(mask):
        edges={t for i,t in enumerate(triples) if int(mask,16)>>i&1}
        cg={(i,j):sum(i in t and j in t for t in edges) for i,j in combinations(range(n),2)}
        colors=[tuple(sorted(cg[tuple(sorted((i,j)))] for j in range(n) if i!=j)) for i in range(n)]
        return tuple(sorted((colors[i],tuple(sorted((colors[j],cg[tuple(sorted((i,j)))]) for j in range(n) if j!=i))) for i in range(n)))
    assert len({inv(x["mask"]) for x in catalog})==len(catalog)
    (HERE/f"kostochka-{n}.json").write_text(json.dumps(catalog),encoding="utf8")
    return catalog

if __name__=="__main__":
    built=build(6)
    print("18 vertices, distinct 486-edge parents:",len(built))
