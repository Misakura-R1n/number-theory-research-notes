"""Construct disjoint half-covers using residue trees with globally matched leaf labels."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from math import lcm
from pathlib import Path
import json

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
from sympy import divisors, factorint, isprime


def recipes(paths):
    result=[]
    seen=set()
    for path in paths:
        pairs=[tuple(map(int,s.split())) for s in Path(path).read_text().splitlines() if s.strip()]
        pattern=tuple(sorted(Counter(m for m,_ in pairs).items()))
        if pattern in seen:
            continue
        seen.add(pattern)
        common=lcm(*(m for m,_ in pairs))
        if common <= 100000:
            assert all(any(x % m == a for m,a in pairs) for x in range(common))
        else:
            from digit_cover273 import Digits
            check=Digits(common,[])
            holes=1
            for m,a in pairs:
                holes=check.cut(holes,m,check.coordinates(m,a))
            assert holes == 0
        result.append((pattern,pairs))
    return result


def run(period, roots, depth, banned, seconds, output, templates):
    primes = list(factorint(period))
    levels = {d: sum(factorint(d).values()) for d in divisors(period)}
    nodes = [d for d in levels if levels[d] <= depth]
    ids = {d: j for j, d in enumerate(nodes)}
    size = len(nodes)
    eligible = {d for d in nodes if d >= 2 and isprime(2*d + 1) and d not in banned}
    capacity = len(eligible)
    names = []
    bounds = []
    costs = []
    row, column, value = [], [], []

    def add(name, bound, cost, terms):
        k = len(names)
        names.append(name)
        bounds.append(bound)
        costs.append(cost)
        for j, c in terms:
            row.append(j)
            column.append(k)
            value.append(c)

    # The first layer transports residue classes. A split by q turns one class
    # into q children. The second transports single-use labels to multiples.
    for d in nodes:
        j = ids[d]
        bound = min(roots*d, capacity)
        add(('leaf', d, 0), bound, 0, [(j,1), (j+size,1)])
        if d in eligible:
            add(('label',d,0), 1, 1, [(j+size,-1)])
        for q in primes:
            target = d*q
            if target not in ids:
                continue
            k = ids[target]
            add(('split',d,q), min(bound,capacity//q), 0, [(j,1),(k,-q)])
            add(('carry',d,q), capacity, 0, [(j+size,1),(k+size,-1)])
        for index,(pattern,pairs) in enumerate(templates):
            if all(d*m in ids for m,_ in pattern):
                add(('template',d,index),min(bound,capacity//len(pairs)),0,
                    [(j,1)]+[(ids[d*m],-count) for m,count in pattern])
    cols = len(names)
    matrix = coo_matrix((value,(row,column)), shape=(2*size,cols)).tocsc()
    demand = np.zeros(2*size)
    demand[ids[1]] = roots
    print('nodes',size,'eligible',capacity,'variables',cols,flush=True)
    if capacity < roots:
        return
    result = milp(costs,integrality=np.ones(cols),bounds=Bounds(np.zeros(cols),bounds),
                  constraints=LinearConstraint(matrix,demand,demand),
                  options={'time_limit':seconds,'mip_rel_gap':1.0,'threads':1})
    print(result.message,flush=True)
    report = dict(period=period,roots=roots,depth=depth,banned=sorted(banned),
                  templates=[pattern for pattern,_ in templates],status=result.message)
    if result.x is not None:
        x = np.rint(result.x).astype(np.int64)
        assert np.all(matrix@x == demand) and np.all(x>=0) and np.all(x<=bounds)
        counts = dict(zip(names,x))
        classes, labels = defaultdict(list), defaultdict(list)
        classes[1] = [(s,0) for s in range(roots)]
        leaves = []
        for d in nodes:
            if counts.get(('label',d,0),0):
                labels[d].append(d)
            for _ in range(counts['leaf',d,0]):
                m = labels[d].pop()
                s,r = classes[d].pop()
                assert d % m == 0
                leaves.append((s,r,d,r%m,m))
            for q in primes:
                for _ in range(counts.get(('carry',d,q),0)):
                    labels[d*q].append(labels[d].pop())
                for _ in range(counts.get(('split',d,q),0)):
                    s,r = classes[d].pop()
                    classes[d*q].extend((s,r+d*a) for a in range(q))
            for index,(_,pairs) in enumerate(templates):
                for _ in range(counts.get(('template',d,index),0)):
                    s,r = classes[d].pop()
                    for m,a in pairs:
                        classes[d*m].append((s,r+d*a))
            assert not classes[d] and not labels[d]
        assert len(leaves) == len({m for _,_,_,_,m in leaves})
        report['leaves'] = leaves
        print('complete',len(leaves),'distinct labels',flush=True)
    output.write_text(json.dumps(report))


if __name__ == '__main__':
    parser=ArgumentParser()
    parser.add_argument('period',type=int)
    parser.add_argument('output',type=Path)
    parser.add_argument('--roots',type=int,default=2)
    parser.add_argument('--depth',type=int,default=10)
    parser.add_argument('--seconds',type=int,default=60)
    parser.add_argument('--ban',type=int,nargs='*',default=[])
    parser.add_argument('--templates',nargs='*',default=[])
    args=parser.parse_args()
    run(args.period,args.roots,args.depth,set(args.ban),args.seconds,args.output,recipes(args.templates))
