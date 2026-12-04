"""Transfer a whole CRT child to a sibling and solve the resulting simultaneous label choices."""
from math import gcd
from collections import defaultdict
from pathlib import Path
from functools import cache
import json,argparse,sys
from probe import read,Universe,HERE
from exchange import factor,elig
from thin import IDPool,CardEnc,Solver,EncType

def hull(u,active,m,r):
    assumptions=active+u.digits(m,r)
    if not u.s.solve(assumptions=assumptions):return None
    x=u.model();h=u.L
    while h!=m:
        v=u.pool.id();u.s.add_clause([-v,*[-a for a in u.digits(h,x)]])
        yes=u.s.solve(assumptions=assumptions+[v])
        if yes:y=u.model()
        u.s.add_clause([-v])
        if not yes:break
        h=gcd(h,y-x)
    return h,x%h

def fill(holes,kept,other,budget):
    if budget<0:return None
    pool=IDPool();cnf=[];opts={};by=defaultdict(list)
    for h,r in holes:
        if any(h%m==0 and r%m==a for m,a in kept.items()):continue
        available=[(d,r%d) for d in elig(h) if d not in kept]
        if not available:return None
        row=[]
        for i in available:
            if i not in opts:opts[i]=pool.id();by[i[0]].append(opts[i])
            row.append(opts[i])
        cnf.append(row)
    hard=[]
    for d,vv in by.items():
        if len(vv)>1:cnf.extend(CardEnc.atmost(vv,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        if d in other:
            z=pool.id();hard.append(z)
            cnf.extend([[-y,z] for y in vv])
    if budget<len(hard):cnf.extend(CardEnc.atmost(hard,budget,vpool=pool,encoding=EncType.seqcounter).clauses)
    with Solver(name='cadical195',bootstrap_with=cnf) as s:
        if not s.solve():return None
        model=set(s.get_model());return {d:r for (d,r),v in opts.items() if v in model}

def search(A,B,limit,derived=True):
    collision=set(A)&set(B);u=Universe(list(A.items()));ext=dict(factor(u.L));cases=[]
    for d in collision:
        for p,e in factor(d):
            for j in range(1,e+1):
                b=p**j;t=A[d]%b;old={m:r for m,r in A.items() if m%b==0 and r%b==t}
                if len(old)>limit:continue
                for a in range(t%(b//p),b,b//p):
                    src={m:r for m,r in A.items() if m%b==0 and r%b==a}
                    if len(src)>limit:continue
                    cases.append((len(src),len(old),p,b,t,a))
    stats=defaultdict(int)
    for _,__,p,b,t,a in sorted(set(cases)):
        rm={m for m,r in A.items() if m%b==0 and r%b==t};kept={m:r for m,r in A.items() if m not in rm}
        sgn=[v if d in kept else -v for d,v in u.controls.items()]
        pp=p**ext[p];co=u.L//pp;shift=co*((t-a)*pow(co,-1,pp)%pp)
        slots=[(m,(r+shift)%m) for m,r in A.items() if m%b==0 and r%b==a]
        hs=[v for m,r in slots if (v:=hull(u,sgn,m,r)) is not None] if derived else slots
        h=fill(hs,kept,B,len(collision)-1-len(kept.keys()&B.keys()));stats['tests']+=1
        if h is not None:
            out=kept|h;v=Universe(list(out.items()));v.close();u.close()
            return out,dict(prime=p,layer=b,target=t,source=a,deleted=sorted(rm),added=sorted(h.items()),before=len(collision),after=sorted(out.keys()&B.keys()),tests=stats['tests'])
    u.close();return None,dict(tests=stats['tests'],before=len(collision),folds_in_scope=len(set(cases)))

def main():
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('left',type=Path);p.add_argument('right',type=Path);p.add_argument('--limit',type=int,default=30);p.add_argument('--raw',action='store_true');p.add_argument('--both',action='store_true');p.add_argument('--rounds',type=int,default=5);a=p.parse_args()
    old=[read(a.left),read(a.right)];rec=[]
    for rnd in range(a.rounds):
        made=False
        for i in (range(2) if a.both else [0]):
            x,r=search(old[i],old[1-i],a.limit,not a.raw);r['side']=i;rec.append(r);print(rnd,r,flush=True)
            if x is not None:old[i]=x;made=True
        if not made:break
    dest=HERE/f'fold-{a.tag}';dest.with_suffix('.json').write_text(json.dumps(rec),encoding='ascii')
    for i,rows in enumerate(old):
        dest.with_suffix(f'.{i}.txt').write_text(''.join(f'{m} {r}\n' for m,r in sorted(rows.items())),encoding='ascii')

if __name__=='__main__':main()
