"""Exhaust regular 18-point 486-edge parents that contain a known 335-edge 16-core."""
from collections import defaultdict
from functools import lru_cache
import argparse
import ctypes
import time
import os
from build_kostochka import HERE, igraph, combinations, json, sys

OLD=HERE.parents[1]/"erdos500-17"
sys.path.insert(0,str(OLD))
from row_benchmark17 import CALLBACK,engine
ts16=list(combinations(range(16),3))
ts18=list(combinations(range(18),3))
ut18=set(ts18)
ones=sum(1<<(5*i) for i in range(16))
parts=[tuple(c) for c in combinations(range(16),11)]
packed=[(sum(1<<(5*i) for i in c),sum(1<<i for i in c)) for c in parts]

def canonical(E):
    missing=sorted(ut18-E)
    g=igraph.Graph(18+len(missing),[(v,18+i) for i,t in enumerate(missing) for v in t])
    p=g.canonical_permutation(color=[0]*18+[1]*len(missing))[:18]
    assert set(p)==set(range(18))
    relabel={v:i for i,v in enumerate(p)}
    canon={tuple(sorted(relabel[v] for v in t)) for t in E}
    return sum(1<<i for i,t in enumerate(ts18) if t in canon)

def test(seed,fn,tight,position):
    old={t for i,t in enumerate(ts16) if seed>>i&1}
    de=[sum(v in t for t in old) for v in range(16)]
    tbl=(ctypes.c_uint*256)()
    for a,b,c in old:
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            tbl[i*16+j]|=1<<k;tbl[j*16+i]|=1<<k
    rows=defaultdict(list)
    orbit_seen=set()
    if tight=="max":
        missing=[t for t in ts16 if t not in old]
        pointgraph=igraph.Graph(16+len(missing),[(v,16+i) for i,t in enumerate(missing) for v in t])
        color=[0]*16+[1]*len(missing)
        def generators(col):
            gens=[tuple(p[:16]) for p in pointgraph.automorphism_group(color=col)]
            assert all(sorted(g)==list(range(16)) and {tuple(sorted(g[v] for v in t)) for t in old}==old
                       for g in gens)
            return gens
        permutations=generators(color)
        base_points=set(); gdata=[0]
        for v in range(16):
            if v in base_points:continue
            orbit=[v];base_points.add(v)
            for j in orbit:
                for p in permutations:
                    if p[j] not in base_points:base_points.add(p[j]);orbit.append(p[j])
            c=color.copy();c[v]=2
            stabilizer=generators(c)
            assert all(p[v]==v for p in stabilizer)
            gdata[0]+=1;gdata.extend([v,len(stabilizer)])
            for p in stabilizer:gdata.extend(p)
        @lru_cache(None)
        def moved(index,mask):
            return sum(1<<permutations[index][v] for v in range(16) if mask>>v&1)
    def store(adj):
        sig=sum(v.bit_count()<<(5*i) for i,v in enumerate(adj))
        rows[sig].append(adj)
    @CALLBACK
    def save(ptr):
        adj=tuple(ptr[:16])
        if tight!="max":
            store(adj);return
        if adj in orbit_seen:return
        group=[adj];orbit_seen.add(adj)
        for g in group:
            store(g)
            for j,p in enumerate(permutations):
                h=[0]*16
                for i,mask in enumerate(g):h[p[i]]=moved(j,mask)
                t=tuple(h)
                if t not in orbit_seen:orbit_seen.add(t);group.append(t)
    if tight=="classified":
        from classified_links import multi
        for adj in multi(position,de):store(adj)
        fn((ctypes.c_int*16)(*de),tbl,save)
    elif tight=="max":fn((ctypes.c_int*16)(*de),tbl,(ctypes.c_int*len(gdata))(*gdata),save)
    elif tight:fn((ctypes.c_int*16)(*de),tbl,save)
    else:fn(16,70,(ctypes.c_int*16)(*[70-d for d in de]),tbl,save)
    if os.environ.get("GLUE_TRACE"):print("links",sum(map(len,rows.values())),"degree groups",len(rows),flush=True)
    keys=list(rows)
    want=sum((81-v)<<(5*i) for i,v in enumerate(de))
    accepted=set();pairs=0
    for a,links in rows.items():
        y=want-a
        if len(keys)<len(parts):
            possibilities=[]
            for b in keys:
                if b<a:continue
                diff=y-b
                if diff<0 or diff&~ones or diff.bit_count()!=11:continue
                S=sum(1<<i for i in range(16) if diff>>(5*i)&1)
                possibilities.append((b,S))
        else:
            possibilities=[(y-cut,S) for cut,S in packed if y-cut>=a and y-cut in rows]
        for b,S in possibilities:
            for i,g in enumerate(links):
                for h in rows[b][i:] if a==b else rows[b]:
                    if any((S>>v&1) and (S&g[v]&h[v]) for v in range(16)):continue
                    pairs+=1
                    joined=old|{(i,16,17) for i in range(16) if S>>i&1}
                    for x,ad in [(16,g),(17,h)]:
                        joined.update((i,j,x) for i,j in combinations(range(16),2) if ad[i]>>j&1)
                    assert len(joined)==486 and all(sum(v in t for t in joined)==81 for v in range(18))
                    accepted.add(canonical(joined))
    return sum(map(len,rows.values())),len(rows),pairs,accepted

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int,default=958)
    p.add_argument("--engine",default="classified");a=p.parse_args()
    seeds=[int(x,16) for x in (OLD/"level-16.txt").read_text().split()]
    known={int(x["canonical"],16) for x in json.loads((HERE/"kostochka-18.json").read_text())}
    tight="classified" if a.engine=="classified" else "max" if a.engine=="collect70max.dll" else a.engine=="collect70.dll"
    if tight=="classified":
        import core15_cache
        core15_cache.load()
        fn=ctypes.CDLL(str(HERE/"collect_classified70.dll")).collect70single
        fn.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_uint),CALLBACK]
        fn.restype=None
    elif tight=="max":
        fn=ctypes.CDLL(str(HERE/a.engine)).collect70max
        fn.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_uint),ctypes.POINTER(ctypes.c_int),CALLBACK]
        fn.restype=None
    elif tight:
        fn=ctypes.CDLL(str(HERE/a.engine)).collect70
        fn.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_uint),CALLBACK]
        fn.restype=None
    else:fn=engine(a.engine)
    found=set();links=pairs=0;st=time.monotonic()
    out=HERE/f"glue486-{a.start}-{a.stop}.txt"
    with out.open("w",encoding="ascii",buffering=1) as f:
        for j,seed in enumerate(seeds[a.start:a.stop],a.start):
            k,groups,yes,children=test(seed,fn,tight,j)
            links+=k;pairs+=yes;found.update(children)
            f.write(f"{j} {seed:x} {k} {groups} {yes} "+" ".join(f"{g:x}" for g in children)+"\n")
            if (j+1)%50==0:print(j+1,links,pairs,len(found),round(time.monotonic()-st,2),flush=True)
    report=dict(cores=a.stop-a.start,links=links,compatible_pairs=pairs,children=len(found),
                extra=[f"{g:x}" for g in found-known],missing=[f"{g:x}" for g in known-found],
                seconds=time.monotonic()-st)
    out.with_suffix(".json").write_text(json.dumps(report),encoding="utf8")
    print({**report,"extra":len(report["extra"]),"missing":len(report["missing"])},flush=True)
