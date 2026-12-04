from collections import Counter
import argparse,ctypes,json,sys
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import monotonic

HERE=Path(__file__).resolve().parent
KDIR=HERE.parent/"fixed-extremal-18"
sys.path.insert(0,str(KDIR))
import core15_cache as cache
from build_kostochka import igraph
from classified_links import independent
T16=tuple(combinations(range(16),3))
T17=tuple(combinations(range(17),3))
ID17={t:i for i,t in enumerate(T17)}
PAIRS=tuple(combinations(range(16),2))
TETS=tuple(tuple(ID17[t] for t in combinations(q,3)) for q in combinations(range(17),4))
QM=tuple(sum(1<<i for i in ids) for ids in TETS)
CB=ctypes.CFUNCTYPE(None,ctypes.POINTER(ctypes.c_uint))
FILE=HERE.parents[1]/"erdos500-17"/"level-16.txt"

@lru_cache(50000)
def canonical(mask):
    missing=[t for i,t in enumerate(T17) if not mask>>i&1]
    G=igraph.Graph(n=17+len(missing),edges=[(v,17+i) for i,t in enumerate(missing) for v in t])
    order=G.canonical_permutation(color=[0]*17+[1]*len(missing))[:17]
    assert sorted(order)==list(range(17))
    perm=[0]*17
    for i,v in enumerate(order):perm[v]=i
    return sum(1<<ID17[tuple(sorted(perm[v] for v in t))] for i,t in enumerate(T17) if mask>>i&1)

def split_links(position,degrees):
    links=set()
    for v,(shared,to_old,old_link) in enumerate(cache.PARENTS[position]):
        need=70-degrees[v]
        if not 0<=need<=15:continue
        for link,deg in cache.all_views(shared):
            mandatory=0
            for k,j in enumerate(to_old):
                short=70-degrees[j]-deg[k]
                if short>1:break
                if short==1:mandatory|=1<<k
            else:
                both=[a&b for a,b in zip(link,old_link)]
                initial=None
                for S in independent((1<<15)-1,mandatory,need,both):
                    if initial is None:
                        initial=[0]*16
                        for i,a in enumerate(to_old):
                            initial[a]=sum(1<<b for k,b in enumerate(to_old) if link[i]>>k&1)
                    ext=initial.copy()
                    for k,j in enumerate(to_old):
                        if S>>k&1:ext[v]|=1<<j;ext[j]|=1<<v
                    links.add(tuple(ext))
    return links

@lru_cache(None)
def engine():
    fn=ctypes.CDLL(str(HERE/"collect.dll")).collect
    fn.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_uint),ctypes.c_int,CB]
    fn.restype=None
    return fn

def direct(degrees,E,unique):
    through=(ctypes.c_uint*256)()
    for a,b,c in E:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
            through[16*i+j]|=1<<k;through[16*j+i]|=1<<k
    out=[]
    @CB
    def take(ptr):out.append(tuple(ptr[:16]))
    engine()((ctypes.c_int*16)(*degrees),through,int(unique),take)
    assert len(set(out))==len(out)
    return set(out)

def verify_link(rows,E,degrees,single):
    assert all(not rows[v]>>v&1 for v in range(16))
    assert all((rows[a]>>b&1)==(rows[b]>>a&1) for a,b in PAIRS)
    assert sum(m.bit_count() for m in rows)==140
    assert all(not(rows[a]>>b&rows[a]>>c&rows[b]>>c&1) for a,b,c in E)
    full=[d+rows[v].bit_count() for v,d in enumerate(degrees)]
    assert min(full)>=70 and (min(full)>70)==single

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--start",type=int,default=0);ap.add_argument("--stop",type=int,default=958)
    ap.add_argument("--check",nargs="*",type=int,default=[])
    args=ap.parse_args();cache.load()
    parents=[int(l,16) for l in FILE.read_bytes().splitlines()]
    assert len(parents)==len(set(parents))==len(cache.PARENTS)==958
    prefix=HERE/f"part-{args.start:03d}-{args.stop:03d}"
    classes=set();check=set(args.check);begin=monotonic()
    dest=prefix.with_suffix(".jsonl")
    progress=[json.loads(l) for l in dest.read_bytes().splitlines()] if dest.exists() else []
    assert all(j["i"]==args.start+k and int(j["core"],16)==parents[args.start+k] for k,j in enumerate(progress))
    for row in progress:classes.update(int(m,16) for m in row["children"])
    with dest.open("a",encoding="utf8",buffering=1) as output:
        for i in range(args.start+len(progress),args.stop):
            P=parents[i];E=[t for j,t in enumerate(T16) if P>>j&1]
            assert len(E)==335
            d=[sum(v in t for t in E) for v in range(16)]
            single=direct(d,E,True);multi=split_links(i,d)
            assert not (single&multi)
            if i in check:assert direct(d,E,False)==single|multi
            head=sum(1<<ID17[t] for t in E)
            local={};profiles=Counter()
            for one,group in [(True,single),(False,multi)]:
                for rows in group:
                    verify_link(rows,E,d,one)
                    h=head|sum(1<<ID17[a,b,16] for a,b in PAIRS if rows[a]>>b&1)
                    c=canonical(h);local.setdefault(c,rows);classes.add(c)
                    profiles[max(r.bit_count() for r in rows)]+=1
            row=dict(i=i,core=f"{P:x}",single=len(single),multi=len(multi),max_degree=profiles,
                     compared_direct=i in check,children={f"{mask:x}":rows for mask,rows in local.items()})
            output.write(json.dumps(row,separators=(",",":"))+"\n")
            if (i+1)%50==0:print(i+1,len(classes),round(monotonic()-begin,2),flush=True)
    print("done",args.start,args.stop,len(classes),round(monotonic()-begin,2),flush=True)

if __name__=="__main__":main()
