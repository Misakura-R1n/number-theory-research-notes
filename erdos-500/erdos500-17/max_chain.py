"""Search the high-density branch before broader deletion catalogues are complete."""
from collections import Counter
from ctypes import CDLL, POINTER, c_int, c_uint
from itertools import combinations
import json
from pathlib import Path
import sys
from time import monotonic

from larger import HERE, PREVIOUS, ladder
from certificate import encode


def extend(order, parent, target, engine):
    old = order - 1
    edges = ladder.triples(old, parent)
    degree = target - len(edges)
    if degree * order > 3 * target:
        return []
    mins = (c_int * old)(*(degree - sum(v in tri for tri in edges) for v in range(old)))
    through = (c_uint * (old * old))()
    for a, b, c in edges:
        for i, j, k in ((a,b,c),(a,c,b),(b,c,a)):
            through[old*i+j] |= 1 << k
            through[old*j+i] |= 1 << k
    models = []
    @ladder.callback_type
    def save(ptr):
        models.append(tuple(ptr[:old]))
    engine(old, degree, mins, through, save)
    keys = set()
    for rows in models:
        link = [(i,j,old) for i,j in combinations(range(old), 2) if rows[i] >> j & 1]
        assert len(link) == degree
        assert all(not (rows[a] >> b & rows[a] >> c & rows[b] >> c & 1) for a,b,c in edges)
        keys.add(ladder.canonical(order, edges + link))
    return keys


def run():
    folder = HERE / 'maximum-chain'
    folder.mkdir(exist_ok=True)
    previous = [int(s,16) for s in (PREVIOUS / 'level-13.txt').read_text().split()]
    assert len(previous) == 138 and all(p.bit_count() == 174 for p in previous)
    engine = CDLL(str(HERE / 'max_chain_rows.dll')).links
    engine.argtypes = [c_int,c_int,POINTER(c_int),POINTER(c_uint),ladder.callback_type]
    engine.restype = None
    for order, targets in ((14,(220,)), (15,(275,)), (16,(336,335)), (17,(406,))):
        children = set()
        start = monotonic()
        for i, parent in enumerate(previous):
            for count in targets:
                found = extend(order,parent,count,engine)
                if found and (order,count) in ((16,336),(17,406)):
                    witness = ladder.triples(order,min(found))
                    e = set(witness)
                    assert len(e) == count and all(
                        any(t not in e for t in combinations(q,3)) for q in combinations(range(order),4))
                    (folder/'witness.json').write_text(json.dumps(dict(n=order,
                        edges=witness,mask=str(encode(order,witness)))),encoding='utf8')
                    print('COUNTEREXAMPLE',order,count,flush=True)
                    return
                children.update(found)
            if (i+1) % 50 == 0:
                print(order,i+1,len(previous),len(children),flush=True)
        path = folder/f'level-{order}.txt'
        path.write_text(''.join(f'{m:x}\n' for m in sorted(children)),encoding='ascii')
        summary = dict(order=order,parents=len(previous),targets=targets,
            classes=dict(Counter(m.bit_count() for m in children)),seconds=round(monotonic()-start,2))
        (folder/f'level-{order}.json').write_text(json.dumps(summary),encoding='utf8')
        print(summary,flush=True)
        previous = sorted(children)


if __name__ == '__main__':
    run()
