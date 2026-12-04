"""Exact branch-and-bound on positive signed sums of a fixed five-element basis."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json
import random
import sys
import time


def extend(mask, x):
    translated = mask << x
    if mask & translated:
        return None
    return mask | translated


def mask_of(B):
    mask = 1
    for x in B:
        mask = extend(mask, x)
        if mask is None:
            return None
    return mask


def update(family, x):
    out = [set(seq) for seq in family]
    for k in range(1, 6):
        out[k].update(v for b in family[k-1] if (v := extend(b,x)) is not None)
    return out


def bits(bb):
    while bb:
        q = bb & -bb
        yield q.bit_length()-1
        bb ^= q


def search(B, goal, cap):
    if mask_of(B) is None:
        raise ValueError(B)
    candidates = sorted({sum(a*x for a,x in zip(s,B))
                         for s in product((-1,0,1),repeat=5)} - set(B))
    xs = [x for x in candidates if x>0]
    adj = [0]*len(xs)
    family = [{1},set(),set(),set(),set(),set()]
    for x in B:
        family = update(family,x)
    for i,x in enumerate(xs):
        incoming = {v for b in family[4] if (v := extend(b,x)) is not None}
        for j in range(i):
            if all(extend(v,xs[j]) is None for v in incoming):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    def color_order(left):
        vertices, bounds = [], []
        color = 0
        while left:
            unblocked = left
            color += 1
            while unblocked:
                v = unblocked & -unblocked
                i = v.bit_length()-1
                vertices.append(i)
                bounds.append(color)
                left ^= v
                unblocked = (unblocked ^ v) & ~adj[i]
        return vertices, bounds
    nodes = 0
    best = list(B)
    def dfs(left, chosen, current):
        nonlocal nodes, best
        nodes += 1
        if nodes>cap:
            raise TimeoutError
        if len(chosen)>len(best):
            best = chosen.copy()
        if len(chosen)>=goal:
            return True
        vs, bounds = color_order(left)
        for i,bound in zip(reversed(vs),reversed(bounds)):
            if len(chosen)+bound<goal:
                return False
            allowed = left & adj[i]
            x = xs[i]
            after = update(current,x)
            created = after[5] - current[5]
            for j in bits(allowed):
                if any(extend(m,xs[j]) is not None for m in created):
                    allowed ^= 1 << j
            if dfs(allowed,chosen+[x],after):
                return True
            left ^= 1 << i
        return False
    try:
        ok = dfs((1<<len(xs))-1,list(B),family)
        outcome = 'found' if ok else 'excluded'
    except TimeoutError:
        outcome = 'unfinished'
    if outcome=='found':
        assert all(mask_of(C) is None for C in combinations(best,6))
    return dict(base=B,candidate_count=len(xs),nodes=nodes,outcome=outcome,
                longest_visited=len(best),witness=best if outcome=='found' else None)


def bases():
    for low in [(1,2,4,8),(1,2,4,9),(1,2,5,10),(2,3,4,8),
                (1,3,5,9),(3,5,6,7),(2,4,5,8),(1,2,7,13),
                (6,9,11,12),(3,6,8,12),(4,6,9,12),(5,6,8,11),
                (2,5,9,13),(1,4,9,16),(2,3,8,13),(5,8,13,21)]:
        for q in range(low[-1]+1,101):
            B=(*low,q)
            if gcd(*B)==1 and mask_of(B):
                yield B
    rng=random.Random(963)
    for _ in range(1300):
        hi=rng.choice([32,48,64,96])
        B=tuple(sorted(rng.sample(range(1,hi+1),5)))
        if gcd(*B)==1 and mask_of(B):
            yield B


if __name__=='__main__':
    here=Path(__file__).resolve().parent
    goal=int(sys.argv[1]) if len(sys.argv)>1 else 32
    cap=int(sys.argv[2]) if len(sys.argv)>2 else 250
    stop=int(sys.argv[3]) if len(sys.argv)>3 else 10000
    if goal <= 5:
        raise ValueError('The 5-set is preselected.')
    results=[]
    start=time.monotonic()
    for B in dict.fromkeys(bases()):
        record=search(B,goal,cap)
        results.append(record)
        if record['outcome']=='found' or len(results)>=stop:
            break
    (here/f'results-{goal}-{cap}-{stop}.json').write_text(json.dumps(results), encoding='utf8')
    print(len(results),Counter(r['outcome'] for r in results),'nodes',sum(r['nodes'] for r in results),
          'max visit',max(r['longest_visited'] for r in results),
          'time',round(time.monotonic()-start,2))
