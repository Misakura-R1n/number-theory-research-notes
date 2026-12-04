"""Restartable minimum-degree catalogue for a 19-point 574-edge counterexample."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic
from itertools import combinations

from larger import HERE, PREVIOUS, ladder
import row_adapter17


OUT=HERE.parent/'erdos500-19'
TARGETS={19:574}
for v in range(19,3,-1):
    TARGETS[v-1]=(TARGETS[v]*(v-3)+v-1)//v
# Orders 8..12 use the minimum-degree bound alone.
CAP={13:174,14:220,15:275,16:335,17:405,18:486,19:574}


def build():
    OUT.mkdir(exist_ok=True)
    src=(HERE/'row_links17.cpp').read_text(encoding='utf8')
    assert src.count('constexpr int limit = 17;')==1
    dst=OUT/'row_links19.cpp'
    dst.write_text(src.replace('constexpr int limit = 17;','constexpr int limit = 19;'),encoding='utf8')
    subprocess.run(['g++','-O3','-std=c++20','-mpopcnt','-fno-tree-vectorize','-DROW_PACK_BOUND',
                    '-DROW_TWINS','-shared','-static-libgcc','-static-libstdc++',str(dst),
                    '-o',str(OUT/'row_orbits19.dll')],check=True)


@cache
def runtime():
    fn=ctypes.CDLL(str(OUT/'row_orbits19.dll')).links_orbits
    fn.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),
                 ctypes.POINTER(ctypes.c_uint),row_adapter17.OrbitCallback]
    fn.restype=None
    return fn


def inpath(n):
    return (PREVIOUS if n==7 else OUT)/f'level-{n}.txt'


@cache
def read(n):
    return tuple(int(row,16) for row in inpath(n).read_bytes().split())


def saves(n,left,right):
    base=OUT/f'order-{n}/parents-{left:07}-{right:07}'
    return base.with_suffix('.json'),base.with_suffix('.txt')


def slice_job(job):
    n,left,right,digest=job
    meta,dest=saves(n,left,right)
    if meta.exists() and dest.exists():
        old=json.loads(meta.read_text())
        if old['input']==digest and old['sha256']==sha256(dest.read_bytes()).hexdigest():
            return old
    row_adapter17._engine=runtime
    output=set()
    models=0
    for parent in read(n-1)[left:right]:
        E=ladder.triples(n-1,parent)
        degrees=[sum(i in t for t in E) for i in range(n-1)]
        upper=n*len(E)//(n-3)
        if n in CAP:
            upper=min(CAP[n],upper)
        for m in range(upper,TARGETS[n]-1,-1):
            weighted=row_adapter17.weighted_links(n,E,degrees,m-len(E))
            for key,k in weighted:
                output.add(key)
                models+=k
                if n==19:
                    from certificate import encode
                    w=ladder.triples(n,key)
                    es=set(w)
                    assert len(es)==574 and all(any(t not in es for t in combinations(q,3))
                                                for q in combinations(range(n),4))
                    (OUT/f'witness-{left}-{right}.json').write_text(json.dumps(
                        dict(n=n,edges=w,mask=str(encode(n,w)))),encoding='utf8')
                    raise RuntimeError('Validated 19-point counterexample')
    tmp=dest.with_suffix('.tmp')
    tmp.write_bytes(''.join(f'{p:x}\n' for p in sorted(output)).encode())
    tmp.replace(dest)
    rec=dict(n=n,left=left,right=right,input=digest,models=models,classes=len(output),
             sha256=sha256(dest.read_bytes()).hexdigest())
    tmp=meta.with_suffix('.tmpmeta')
    tmp.write_text(json.dumps(rec),encoding='utf8')
    tmp.replace(meta)
    return rec


def stage(n,workers):
    population=len(read(n-1))
    digest=sha256(inpath(n-1).read_bytes()).hexdigest()
    (OUT/f'order-{n}').mkdir(exist_ok=True)
    width=32
    jobs=[(n,s,min(s+width,population),digest) for s in range(0,population,width)]
    start=monotonic()
    found=set()
    models=0
    with ProcessPoolExecutor(workers) as pool:
        for rec in pool.map(slice_job,jobs):
            _,p=saves(n,rec['left'],rec['right'])
            found.update(int(s,16) for s in p.read_bytes().split())
            models+=rec['models']
    out=inpath(n)
    out.write_bytes(''.join(f'{p:x}\n' for p in sorted(found)).encode())
    rec=dict(n=n,threshold=TARGETS[n],parents=population,models=models,
             counts=dict(sorted(Counter(x.bit_count() for x in found).items())),
             classes=len(found),input=digest,sha256=sha256(out.read_bytes()).hexdigest(),
             seconds=round(monotonic()-start,2))
    (OUT/f'level-{n}.json').write_text(json.dumps(rec,indent=2),encoding='utf8')
    print(rec,flush=True)


if __name__=='__main__':
    if sys.argv[1]=='build':build()
    else:
        for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
            stage(n,int(sys.argv[3]))
