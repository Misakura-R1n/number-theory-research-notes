"""Verify the exhaustive catalogues using a separate row search and relabeling witness.

Checking equality after an explicit permutation of the old point labels makes
deduplication sound even without assuming that BLISS always gives canonical labels.
"""
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from collections import Counter
from hashlib import sha256
import argparse
import ctypes
import json
import os
import sys
import time
sys.path.insert(0,str(Path(os.environ["TEMP"])/"erdos500-graph-runtime"))
import igraph


@lru_cache(None)
def rows(n):
    return tuple(combinations(range(n),3))

@lru_cache(None)
def encode_at(n):
    return {e:i for i,e in enumerate(rows(n))}

@lru_cache(None)
def level(n):
    entries=[int(s,16) for s in Path(f"level-{n}.txt").read_text().split()]
    assert len(set(entries))==len(entries) and entries==sorted(entries)
    return entries,set(entries)

thresholds=[0,0,0,1,3,7,13,22,35,52,74,101,134,174,221]
callback=ctypes.CFUNCTYPE(None,ctypes.POINTER(ctypes.c_uint))

@lru_cache(None)
def lib():
    fn=ctypes.CDLL(str(Path(__file__).with_name("link_recheck.dll").resolve())).rowlinks
    fn.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_uint),callback]
    fn.restype=None
    return fn

def relabel(n,triples):
    all_t=rows(n)
    present=set(triples)
    color_t=[e for e in all_t if e not in present] if 2*len(present)>len(all_t) else sorted(present)
    g=igraph.Graph(n+len(color_t),[(n+i,j) for i,e in enumerate(color_t) for j in e])
    ordering=g.canonical_permutation(color=[0]*n+[1]*len(color_t))
    # Explicitly confirm canonical relabeling is an actual point permutation.
    assert sorted(ordering[:n])==list(range(n))
    labels={old:new for new,old in enumerate(ordering[:n])}
    r=encode_at(n)
    return sum(1<<r[tuple(sorted((labels[a],labels[b],labels[c])))] for a,b,c in present)

def chunk(arg):
    n,first,last=arg
    old=n-1
    prior,_=level(old)
    _,known=level(n)
    seen=set()
    total=0
    for idx in range(first,last):
        parent=prior[idx]
        tri=[v for i,v in enumerate(rows(old)) if parent&(1<<i)]
        actual=set(tri)
        assert all(not all(e in actual for e in combinations(q,3)) for q in combinations(range(old),4))
        de=[sum(u in t for t in tri) for u in range(old)]
        masks=(ctypes.c_uint*(old*old))()
        for i,j in combinations(range(old),2):
            mask=sum(1<<k for k in range(old) if tuple(sorted((i,j,k))) in actual)
            masks[old*i+j]=masks[old*j+i]=mask
        for add in range(old*(old-1)//2+1):
            m=len(tri)+add
            if m<thresholds[n] or (n==14 and m!=221) or n*add>3*m: continue
            mins=(ctypes.c_int*old)(*[add-d for d in de])
            bad=[]
            @callback
            def observe(ad):
                nonlocal total
                try:
                    link=[(i,j,old) for i,j in combinations(range(old),2) if ad[i]&(1<<j)]
                    assert len(link)==add
                    assert all(not (ad[i]&(1<<j) and ad[i]&(1<<k) and ad[j]&(1<<k)) for i,j,k in tri)
                    assert all(de[i]+ad[i].bit_count()>=add for i in range(old))
                    key=relabel(n,tri+link)
                    assert key in known,(n,idx,m,key)
                    seen.add(key)
                    total+=1
                except Exception as ex:
                    bad.append(repr(ex))
            lib()(old,add,mins,masks,observe)
            if bad: raise RuntimeError(bad[:3])
    return total,seen

def verify(n,workers):
    begin=time.monotonic()
    old=len(level(n-1)[0])
    tasks=[(n,i,min(old,i+20)) for i in range(0,old,20)]
    seen=set()
    links=0
    with ProcessPoolExecutor(workers) as pool:
        for k,s in pool.map(chunk,tasks): links+=k;seen.update(s)
    assert seen==level(n)[1]
    f=Path(f"level-{n}.txt")
    report=dict(n=n,parents=old,labeled_links=links,classes=len(seen),
                by_edges=dict(Counter(x.bit_count() for x in seen)),
                catalogue_sha256=sha256(f.read_bytes()).hexdigest(),seconds=round(time.monotonic()-begin,2))
    Path(f"independent-{n}.json").write_text(json.dumps(report),encoding="utf8")
    print(report,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("low",type=int);p.add_argument("high",type=int)
    p.add_argument("--workers",type=int,default=5);a=p.parse_args()
    assert level(3)[0]==[1]
    assert all((j-3)*thresholds[j]>j*(thresholds[j-1]-1) for j in range(4,15))
    for n in range(a.low,a.high+1):verify(n,a.workers)
