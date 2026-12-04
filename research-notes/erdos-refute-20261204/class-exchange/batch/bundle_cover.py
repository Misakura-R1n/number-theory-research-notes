"""Exact finite coverings of whole arithmetic progressions by available shifted-prime labels."""
from functools import cache
from math import gcd,lcm
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import argparse,json,sys
import numpy as np
from sympy import divisors,isprime
from probe import read,HERE,EX,ROOT
from transfer import restricted

@cache
def prime_label(m):return m>1 and bool(isprime(2*m+1))

def templates(d,Q,banned):
    div=list(map(int,divisors(d)));by={}
    for q in range(1,Q+1):
        options=sorted((g*q for g in div if gcd(q,d//g)==1 and prime_label(g*q) and g*q not in banned),reverse=True)
        if options:by[q]=options
    out=[]
    def use(spec):
        if all(len(by.get(q,()))>=c for q,c in Counter(q for q,r in spec).items()):
            take=Counter();ans=[]
            for q,r in spec:
                m=by[q][take[q]];take[q]+=1;ans.append((m,r,q))
            out.append(ans)
    use([(1,0)])
    for q,options in by.items():
        if q>1 and len(options)>=q:use([(q,j) for j in range(q)])
    use([(2,0),(3,0),(4,1),(6,1),(12,11)])
    use([(2,0),(3,0),(4,1),(8,3),(12,7),(24,23)])
    # Each pattern splits every remaining arithmetic progression into p children and fills
    # every immediately available leaf. Different children share the same multiplicity bounds.
    def grow(t,active,spec,depth):
        for p in (2,3,5,7):
            u=t*p
            if u>Q:continue
            children=[a+t*j for a in active for j in range(p)]
            b=min(len(children),len(by.get(u,())))
            if not b and depth==0:continue
            if spec and len(children)>60:continue
            longer=spec+[(u,j) for j in children[:b]]
            if b==len(children):use(longer)
            elif depth<3:grow(u,children[b:],longer,depth+1)
    grow(1,[0],[],0)
    if not out:return []
    return min(out,key=lambda a:(len(a),-min(m for m,r,q in a),-sum(m for m,r,q in a)))

def run(tag,source,guardpath,protect,drop,T,Q,alpha,limit):
    A=read(source);B=read(protect);guard=read(guardpath) if guardpath else None
    kept={m:r for m,r in A.items() if m not in drop};banned=set(A)|set(B)|{2}
    T=lcm(T,*drop,*(m for m,r in (guard or {}).items() if kept.get(m)!=r))
    holes=restricted(A,kept,drop,T,guard);start=len(holes);ds=list(map(int,divisors(T)));pool={d:templates(d,Q,banned) for d in ds};used=set();record=[]
    print('START',T,start,'available targets',sum(map(bool,pool.values())),flush=True)
    for step in range(limit):
        if not len(holes):break
        best=None
        for d in ds:
            bundle=pool[d]
            if bundle and any(m in used for m,_,_ in bundle):bundle=pool[d]=templates(d,Q,banned|used)
            if not bundle:continue
            coords,cnt=np.unique(holes%d,return_counts=True);at=int(np.argmax(cnt));gain=int(cnt[at]);a=int(coords[at])
            value=(gain/len(bundle)**alpha,gain,-len(bundle),-d)
            if best is None or value>best[0]:best=(value,d,a,bundle)
        if best is None:break
        _,d,a,bundle=best;new=[(m,(a+d*j)%m) for m,j,q in bundle];assert not used.intersection(m for m,r in new)
        # Verify the template by enumerating its own small quotient period.
        period=lcm(*(q for m,j,q in bundle));assert period<=max(Q,24)*4
        assert all(any((a+d*z-r)%m==0 for m,r in new) for z in range(period))
        used.update(m for m,r in new);before=len(holes);holes=holes[holes%d!=a]
        record.append(dict(d=d,a=a,classes=new,exhaustive_period=period,removed=before-len(holes)))
        if step<6 or step%50==49:print(step+1,d,len(new),before-len(holes),len(holes),flush=True)
    data=dict(source=str(source),guard=str(guardpath),protect=str(protect),drop=drop,base=T,start=start,remaining=len(holes),used=len(used),steps=record,residues=holes.tolist())
    (HERE/f'bundles-{tag}.json').write_text(json.dumps(data,separators=(',',':')),encoding='ascii')
    if not len(holes):
        from probe import Universe
        full=kept|{m:r for item in record for m,r in item['classes']};u=Universe(list(full.items()));u.close()
        (HERE/f'bundles-{tag}-half.txt').write_text(''.join(f'{m} {r}\n' for m,r in sorted(full.items())),encoding='ascii')
    print('END',tag,start,len(holes),len(used),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('drop',type=int,nargs='+');p.add_argument('--source',type=Path,default=EX/'thin-001.txt');p.add_argument('--protect',type=Path,default=HERE/'nine-reroute96.txt');p.add_argument('--guard',type=Path);p.add_argument('--base',type=int,default=221760);p.add_argument('--q',type=int,default=71);p.add_argument('--alpha',type=float,default=.9);p.add_argument('--limit',type=int,default=20000);a=p.parse_args();run(a.tag,a.source,a.guard,a.protect,a.drop,a.base,a.q,a.alpha,a.limit)
