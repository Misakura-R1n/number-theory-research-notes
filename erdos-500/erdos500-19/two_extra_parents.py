"""List maximal legal parents with two new triples and at least 484 old-vertex edges."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import time

from two_new_triples import base, block_masks, index, models, separate, triples


def minimum_removals(clauses, maximum):
    # Empty clauses mean that all four faces are new; this cannot occur here.
    if not clauses:
        return [0]
    solutions=set()
    def visit(chosen, left):
        remaining=[c for c in clauses if not chosen & c]
        if not remaining:
            solutions.add(chosen)
            return
        if not left:
            return
        clause=min(remaining,key=int.bit_count)
        while clause:
            v=clause & -clause
            clause ^= v
            visit(chosen | v,left-1)
    visit(0, maximum)
    return [a for a in solutions if all(any((c & a)==(1<<i) for c in clauses) for i in indices(a))]

def indices(mask):
    while mask:
        low=mask & -mask
        yield low.bit_length()-1
        mask ^= low

def classify():
    from sys import path
    import os
    path.insert(0,str(Path(os.environ['TEMP'])/'erdos500-graph-runtime'))
    import igraph
    def key(raw):
        missing=[t for i,t in enumerate(triples) if not raw>>i&1]
        g=igraph.Graph(18+len(missing),[(v,18+j) for j,t in enumerate(missing) for v in t])
        pi=g.canonical_permutation(color=[0]*18+[1]*len(missing))[:18]
        mapping={v:i for i,v in enumerate(pi)}
        assert len(mapping)==18 and set(mapping)==set(range(18))
        return sum(1 << index[tuple(sorted(mapping[v] for v in triples[i]))] for i in indices(raw))
    unique={}
    stats=Counter()
    for im,model in enumerate(models):
        original=int(model['mask'],16)
        E={t for i,t in enumerate(triples) if original>>i&1}
        missing=[t for t in triples if t not in E]
        faces={t:block_masks(E,t) for t in missing}
        unions={t:[a|b|c for a,b,c in combinations(faces[t],3)] for t in missing}
        scan=[t for t in missing if len(faces[t])<=4]
        local=set()
        for t,u in combinations(scan,2):
            if separate(unions[t],faces[u]):
                continue
            clauses=faces[t]+faces[u]
            quad=set(t)|set(u)
            if len(quad)==4:
                other=[w for w in combinations(sorted(quad),3) if w!=t and w!=u]
                if all(w in E for w in other):
                    clauses=clauses+[sum(1<<index[w] for w in other)]
            for removed in minimum_removals(clauses,4):
                raw=(original & ~removed) | (1<<index[t]) | (1<<index[u])
                assert raw.bit_count()>=484
                local.add(raw)
        for raw in sorted(local):
            canon=key(raw)
            if canon not in unique:
                unique[canon]=dict(raw=format(raw,'x'),canon=format(canon,'x'),edges=raw.bit_count(),
                                   origin=im,count=0)
            unique[canon]['count']+=1
        stats['uncanonicalized_parents']+=len(local)
        print(im,len(scan),len(local),len(unique),flush=True)
    rec=dict(counts=dict(Counter(o['edges'] for o in unique.values())),
             stats=stats, parents=list(unique.values()))
    (base/'two-extra-parents.json').write_text(json.dumps(rec),encoding='utf8')
    print(rec['counts'],rec['stats'],flush=True)

if __name__=='__main__':classify()

