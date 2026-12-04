"""Vary blow-up sizes while searching directly for a sub-budget system of deleted face types."""
from itertools import combinations
from functools import lru_cache
from math import prod
from random import Random
import argparse,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
@lru_cache(2000)
def skeleton(rows,b):
    a=len(rows);qs=[];masks={}
    for u,v in combinations(range(a),2):
        plus=[a+j for j in range(b) if rows[u]>>j&1 and not rows[v]>>j&1]
        minus=[a+j for j in range(b) if rows[v]>>j&1 and not rows[u]>>j&1]
        for j in plus:
            for k in minus:
                q=tuple(sorted((u,v,j,k)));i=len(qs);fs=list(combinations(q,3));qs.append(fs)
                for f in fs:masks[f]=masks.get(f,0)|(1<<i)
    return qs,masks
def evaluate(rows,b,w,off=0):
    a=len(rows);A=sum(w[:a]);B=sum(w[a:]);rs=[sum(w[a+j] for j in range(b) if r>>j&1) for r in rows];cs=[sum(w[i] for i in range(a) if not rows[i]>>j&1) for j in range(b)]
    D=0
    for t in range(1,max(A,B)+abs(off)+1):
        u=max(0,min(A,t-max(off,0)));v=max(0,min(B,t-max(-off,0)))
        D+=max(0,u*v-sum(w[i]*max(0,v-r) for i,r in enumerate(rs))-sum(w[a+j]*max(0,u-c) for j,c in enumerate(cs)))
    if not D:return 0,0,()
    qs,faces=skeleton(rows,b)
    weights={f:prod(w[i] for i in f) for f in faces}
    @lru_cache(None)
    def opt(todo):
        if not todo:return 0,()
        k=(todo&-todo).bit_length()-1
        return min((weights[f]+opt(todo&~faces[f])[0],(f,)+opt(todo&~faces[f])[1]) for f in qs[k])
    z,F=opt((1<<len(qs))-1);return D,z,F

def run(a,b,n,rng):
    r=Random(rng);best=100
    for i in range(n):
        rows=tuple(sorted(r.getrandbits(b) for _ in range(a)));w=[r.choice([1,1,2,2,3,5,8,13,21]) for _ in range(a+b)]
        for off in [0,r.randint(-3,3)]:
            D,Z,faces=evaluate(rows,b,w,off)
            if D:
                if Z/D<best:best=Z/D
                if Z<D:
                    print('FAIL',rows,b,w,off,D,Z,faces,flush=True);return
    print('done',a,b,n,best,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('a',type=int);p.add_argument('b',type=int);p.add_argument('n',type=int);p.add_argument('--seed',type=int,default=9301);q=p.parse_args();run(q.a,q.b,q.n,q.seed)
