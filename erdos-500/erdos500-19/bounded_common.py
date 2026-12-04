"""Search regular 18-point extensions with codegrees <=10 and a 273-edge deletion."""
from concurrent.futures import ProcessPoolExecutor
import ctypes
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import random
import sys
from time import monotonic


HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/'erdos500-17'
sys.path.insert(0,str(SOURCE))
from larger import ladder

PAIR_OUT=ctypes.CFUNCTYPE(None,ctypes.c_int,ctypes.c_int)


@cache
def pair_engine():
    fn=ctypes.CDLL(str(HERE/'bounded_common.dll')).compatible
    fn.restype=ctypes.c_longlong
    fn.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_uint),
                 ctypes.POINTER(ctypes.c_uint),PAIR_OUT]
    return fn


@cache
def row_engine():
    fn=ctypes.CDLL(str(SOURCE/'row_orbits17.dll')).links
    fn.restype=None
    fn.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),
                 ctypes.POINTER(ctypes.c_uint),ladder.callback_type]
    return fn


def compatible(n,s,links,restricted):
    array=(ctypes.c_uint*(n*len(links)))(*(v for row in links for v in row))
    only_one=(ctypes.c_uint*n)(*restricted)
    pairs=[]
    @PAIR_OUT
    def save(i,j):
        pairs.append((i,j))
    k=pair_engine()(n,s,len(links),array,only_one,save)
    assert k==len(pairs)
    return pairs


def selftest():
    rng=random.Random(18914)
    total=0
    accepted=0
    for n in range(4,9):
        for s in range(2,n):
            graphs=[]
            for _ in range(16):
                rows=[0]*n
                for i,j in combinations(range(n),2):
                    if rng.randrange(3)==0:
                        rows[i]|=1<<j
                        rows[j]|=1<<i
                graphs.append(tuple(rows))
            restricted=graphs[-1]
            actual=set(compatible(n,s,graphs,restricted))
            expected=set()
            for i,j in combinations(range(len(graphs)),2):
                a,b=graphs[i],graphs[j]
                if any(x&y&z for x,y,z in zip(a,b,restricted)):
                    continue
                pos=[v for v in range(n) if max(a[v].bit_count(),b[v].bit_count())<s]
                if any(all(not (a[v]&b[v]&(1<<w)) for v,w in combinations(U,2))
                       for U in combinations(pos,s)):
                    expected.add((i,j))
            assert expected==actual
            total+=len(graphs)*(len(graphs)-1)//2
            accepted+=len(actual)
    assert accepted>0
    return dict(pairs=total,accepted=accepted)


def analyze(job):
    n,parent=job
    if n==12:
        s,d,minimum,maximum,regularity=8,39,134,55,15
    else:
        s,d,minimum,maximum,regularity=10,61,273,81,18
    edges=ladder.triples(n,parent)
    assert len(edges)==minimum and d==maximum-2*s
    degrees=[sum(v in t for t in edges) for v in range(n)]
    if min(degrees)<maximum-3*s:
        return 0,0,[]
    ts=(ctypes.c_uint*(n*n))()
    for a,b,c in edges:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
            ts[n*i+j]|=1<<k
            ts[n*j+i]|=1<<k
    if any(v.bit_count()>s for v in ts):return 0,0,[]
    blocked=[sum(1<<j for j in range(n) if ts[n*i+j].bit_count()==s) for i in range(n)]
    only_one=[sum(1<<j for j in range(n) if ts[n*i+j].bit_count()>=s-1) for i in range(n)]
    mins=(ctypes.c_int*n)(*(d-a for a in degrees))
    links=[]
    @ladder.callback_type
    def save(ptr):
        row=tuple(ptr[:n])
        if all(r.bit_count()<=s and not (r&b) for r,b in zip(row,blocked)):
            links.append(row)
    row_engine()(n,d,mins,ts,save)
    assert len(set(links))==len(links)
    pairs=compatible(n,s,links,only_one)
    output=[]
    if pairs:
        used={i for pair in pairs for i in pair}
        output=[dict(parent=format(parent,'x'),pairs=pairs,links={i:links[i] for i in used})]
    return len(links),len(pairs),output


def main(n,workers,sample=0):
    if n==12:
        file=HERE.parent/'erdos500-14/level-12.txt'; target=134
    elif n==15:
        file=SOURCE/'level-15.txt'; target=273
    else:
        raise ValueError(n)
    parents=[int(s,16) for s in file.read_bytes().split()]
    parents=[m for m in parents if m.bit_count()==target]
    assert len(parents)=={12:4881,15:23712}[n]
    if sample:parents=random.Random(61392).sample(parents,sample)
    start=monotonic()
    links=pairs=0
    examples=[]
    control=selftest()
    with ProcessPoolExecutor(workers) as pool:
        for i,(a,b,records) in enumerate(pool.map(analyze,((n,p) for p in parents),chunksize=4),1):
            links+=a
            pairs+=b
            examples.extend(records)
            if i%1000==0:print(i,len(parents),links,pairs,round(monotonic()-start,2),flush=True)
    report=dict(parent_points=n,parents=len(parents),links=links,compatible=pairs,selftest=control,
                seconds=round(monotonic()-start,2),examples=examples)
    (HERE/f'low-codegree-{n}-{len(parents)}.json').write_text(json.dumps(report),encoding='utf8')
    print({k:v for k,v in report.items() if k!='examples'},flush=True)


if __name__=='__main__':
    main(*map(int,sys.argv[1:]))
