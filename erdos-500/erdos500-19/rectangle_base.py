"""Certify equal blow-ups of every small bipartite orientation by explicit 4-cycle packings."""
from functools import cache
from itertools import combinations_with_replacement,permutations
from math import gcd
from pathlib import Path
from hashlib import sha256
import json,gzip,argparse
from rectangle_packing import values

ROOT=Path(__file__).resolve().parent
def perm_tables(b):
    return [[sum(((r>>i)&1)<<p[i] for i in range(b)) for r in range(1<<b)] for p in permutations(range(b))]
def canonical(row,table):
    return min(tuple(sorted(t[r] for r in row)) for t in table)

def pack(cs,k):
    size=len(cs);nb=[sum(1<<i for i,ss in enumerate(cs) if set(S).intersection(ss)) for S in cs]
    @cache
    def choose(av,need):
        if not need:return ()
        if av.bit_count()<need:return None
        opts=[i for i in range(size) if av>>i&1]
        col=max(opts,key=lambda i:(av&nb[i]).bit_count());v=1<<col
        yes=choose(av&~nb[col],need-1)
        if yes is not None:return (col,)+yes
        return choose(av^v,need)
    return choose((1<<size)-1,k)

def run(a,b):
    table=perm_tables(b);seen=set();records=[];fail=[];count=0
    for rows in combinations_with_replacement(range(1<<b),a):
        if rows in seen:continue
        images={tuple(sorted(t[r] for r in rows)) for t in table}
        seen.update(images);count+=1
        d,p,cs,ct=values(a,b,rows)
        if not d:records.append((rows,0,[]));continue
        f=pack(cs,d)
        if f is not None:records.append((rows,d,list(f)));continue
        fail.append((rows,d))
    target=ROOT/f'rectangle-base-{a}x{b}.json.gz'
    target.write_bytes(gzip.compress(json.dumps(dict(a=a,b=b,seen=len(seen),cases=count,passes=records,unsolved=fail),separators=(',',':')).encode('ascii'),mtime=0))
    print(a,b,count,len(records),len(fail),fail[:4],sha256(target.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('a',type=int);p.add_argument('b',type=int);z=p.parse_args();run(z.a,z.b)
