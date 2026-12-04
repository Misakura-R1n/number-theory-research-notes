"""Construct small detecting matrices in ternary cubes by exact subset-sum tests."""
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

here = Path(__file__).resolve().parent


def vectors(d):
    return [v for v in product((-1, 0, 1), repeat=d)
            if next((x for x in v if x), 0) == 1]


def encode(v, base):
    return sum(x*base**i for i, x in enumerate(v))


def independent(cols):
    seen = {0}
    for v in cols:
        key = encode(v, 2*len(cols)+1)
        more = {s+key for s in seen}
        if more & seen:
            return False
        seen |= more
    return True


def find(d, goal, tries):
    V = vectors(d)
    if d <= 3:
        return next((list(C) for C in combinations(V,goal) if independent(C)), None)
    rng=Random(9134+d)
    for _ in range(tries):
        rng.shuffle(V)
        seen={0}
        cols=[]
        for v in V:
            key=encode(v, 2*goal+1)
            more={s+key for s in seen}
            if seen & more:
                continue
            seen |= more
            cols.append(v)
            if len(cols)==goal:
                assert independent(cols)
                return cols
    return None


if __name__ == '__main__':
    records={}
    for d in range(1,7):
        for goal in (2*d,2*d-1):
            witness=find(d,goal,200)
            if witness is not None:
                assert independent(witness)
                records[d]=witness
                print(d,len(witness),flush=True)
                break
        if len(records.get(d,[]))==2*d and all(t in records for t in range(1,d)):
            break
    (here/'detecting-cores.json').write_text(json.dumps(records,indent=2),encoding='ascii')
