"""Free actual odd-side moduli for the other parity while preserving all odd integers."""
from pathlib import Path
from math import lcm,gcd
from functools import reduce
import argparse,json
import numpy as np
from probe import HERE,EX,ROOT,read,eligible,optimize,Universe

def restricted(rows,remaining,drop,T,guard=None):
    points=np.zeros(T,dtype=bool)
    for m in drop:
        assert T%m==0
        points[rows[m]::m]=True
    if guard:
        needed=np.zeros(T,dtype=bool)
        for m,r in guard.items():
            if remaining.get(m)!=r:
                assert T%m==0
                needed[r::m]=True
        points&=needed
    for m,r in remaining.items():
        if T%m==0:points[r::m]=False
    return np.flatnonzero(points)

def project(old,U,q,kept):
    P=old*q
    X=(U[:,None]+old*np.arange(q,dtype=np.int64)).ravel()
    for m,r in kept.items():
        if P%m==0 and old%m:X=X[X%m!=r]
    return X

def mainrun(tag,drop,protect,limit,seed,base,trials,source,guardfile):
    A=read(source);B=read(protect)
    kept={m:r for m,r in A.items() if m not in drop}
    guard=read(guardfile) if guardfile else None
    guardmods=[m for m,r in guard.items() if kept.get(m)!=r] if guard else []
    T=lcm(base,*drop,*guardmods);Lold=lcm(*A);assert Lold%T==0
    E=restricted(A,kept,drop,T,guard)
    banned=set(A)|set(B)|{2};rng=np.random.default_rng(seed)
    initial=(T,E,[],frozenset());beam=[initial];best=initial
    print('target',drop,'base holes',len(E),T,flush=True)
    for step in range(9):
        by={}
        for old,U,route,used in beam:
            for q in ([1] if step==0 else (2,3,5,7,11,13,17,19,23,29,31,37,41)):
                P=old*q
                if P>2**61 or len(U)*q>limit:continue
                if sum(ax==q for ax,cl in route)>=(1 if q>17 else 3):continue
                fresh=[m for m in eligible(P) if m not in banned and m not in used]
                if not fresh and step and Lold%P and not any(P%m==0 and old%m for m in kept):continue
                X=project(old,U,q,kept)
                rem,items=optimize(X,fresh,rng,trials,2 if len(X)<5000 else 0)
                curr=(P,rem,route+[(q,items)],used|{m for m,r in items})
                if not len(rem):
                    all_new=dict(i for qq,ls in curr[2] for i in ls)
                    newA=kept|all_new
                    assert len(all_new)==sum(len(i) for qq,i in curr[2]) and not set(all_new)&banned
                    u=Universe(list(newA.items()));u.close()
                    # Independent sparse reverse replay: use all fixed classes at each stage, any order.
                    rr=restricted(A,kept,drop,T,guard);p=T
                    for qq,ss in curr[2]:
                        Y=np.concatenate([rr+j*p for j in range(qq)]);p*=qq
                        for m,r in kept.items():
                            if p%m==0:Y=Y[Y%m!=r]
                        for m,r in ss:Y=Y[Y%m!=r]
                        rr=Y
                    assert not len(rr)
                    rec=dict(drop=drop,closed=True,base=T,holes=len(E),P=P,route=curr[2],added=len(all_new),protect=str(protect),source=str(source),guard=str(guardfile))
                    (HERE/f'{tag}-half.txt').write_text(''.join(f'{m} {a}\n' for m,a in sorted(newA.items())),encoding='ascii')
                    (HERE/f'{tag}.json').write_text(json.dumps(rec,separators=(',',':')),encoding='utf8')
                    print('FREED',drop,len(all_new),[qq for qq,ss in curr[2]],flush=True);return
                if len(rem)/P<len(best[1])/best[0]:best=curr
                if P not in by or len(rem)<len(by[P][1]):by[P]=curr
        if not by:break
        by_size=sorted(by.values(),key=lambda z:len(z[1]))[:2]
        by_rate=sorted(by.values(),key=lambda z:len(z[1])/z[0])
        beam=by_size+[z for z in by_rate if all(z[0]!=w[0] for w in by_size)][:2]
        print(step,[(len(z[1]),round(z[0]/len(z[1]))) for z in beam],flush=True)
    z=best;rec=dict(drop=drop,closed=False,base=T,holes=len(E),P=z[0],remaining=len(z[1]),route=z[2],protect=str(protect))
    (HERE/f'{tag}.json').write_text(json.dumps(rec,separators=(',',':')),encoding='utf8')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('drop',nargs='+',type=int)
    p.add_argument('--protect',type=Path,default=HERE/'selfridge-half.txt')
    p.add_argument('--source',type=Path,default=EX/'thin-001.txt')
    p.add_argument('--guard',type=Path)
    p.add_argument('--base',type=int,default=332640);p.add_argument('--limit',type=int,default=25000)
    p.add_argument('--seed',type=int,default=27319);p.add_argument('--trials',type=int,default=2)
    a=p.parse_args();mainrun(a.tag,a.drop,a.protect,a.limit,a.seed,a.base,a.trials,a.source,a.guard)
