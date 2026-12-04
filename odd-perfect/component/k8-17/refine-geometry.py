"""Corner enclosure and common-radical consistency for arbitrary five-prime rows."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import prod, log2
import argparse, json
from pathlib import Path
from time import monotonic

ROOT=Path(__file__).resolve().parent
UNIT=10**7
def divup(n,d):return -(-n//d)

def halves(l,h):
    m=(l+h)//2
    return [(l,h)] if l==h else [(l,m),(m+1,h)]

def merge(spans):
    items=[]
    for l,h in sorted(spans):
        if items and items[-1][1]+1>=l:items[-1][1]=max(items[-1][1],h)
        else:items.append([l,h])
    return items

def refine(file,depth):
    orig=json.loads(file.read_text())
    fourth=orig.get('fourth',257)
    fifth=orig['q5']
    primes=(3,5,17,fourth,fifth)
    R=prod(primes);F=2*prod(s-1 for s in primes);gap=F-R
    tally=Counter()
    sections=defaultdict(list)
    @lru_cache(maxsize=80000)
    def corner(p,v):
        u=gap*p-F
        qn=F*(p-1)+v;rn=R*p*qn+(v-3)*u
        return 2*R*p*qn*rn,u*u*v,((p,1),(qn,u),(rn,u*v))
    def T(p):
        return F*(p-1)*R*p-3*(gap*p-F)
    def weight(A,B,index):
        n,d,qs=A;p,q=qs[index]
        e=max(3,int((log2(n)-log2(d))/(log2(p)-log2(q)))-1)
        while n*q**e>d*p**e:e+=1
        while e>3 and n*q**(e-1)<=d*p**(e-1):e-=1
        n,d,qs=B;p,q=qs[index]
        return min(UNIT,divup(n*q**e*UNIT,d*p**e))
    @lru_cache(maxsize=50000)
    def powers_at(lo):
        vals=[]
        for p in primes:
            t=p
            while t<lo:t*=p
            vals.append(t)
        return tuple(vals)
    def recurse(a,b,c,d,level):
        # Coordinates for p are integers, so no fractional sixth primes enter the bounds.
        lo=max(fifth+1,divup(F+a,gap));lo+=lo%2==0
        hi=(F+b)//gap;hi-=hi%2==0
        if lo>hi:return
        if d%2==0:d-=1
        if c%2==0:c+=1
        if c>d:return
        u=lo*gap-F;v=hi*gap-F
        if u*u>F*R+gap*d or c*c>T(hi):
            tally['empty']+=1;return
        wholly=(c>=3 and v*v<=F*R+gap*c and d*d<=T(lo))
        if wholly:
            ac,ad,bc,bd=corner(lo,c),corner(lo,d),corner(hi,c),corner(hi,d)
            l=divup(bd[0],bd[1]);h=ac[0]//ac[1]
            ws=[weight(bd,ac,0),weight(ad,bc,1),weight(ac,bd,2)]
            uppers=[hi,ad[2][1][0]//ad[2][1][1],ac[2][2][0]//ac[2][2][1]]
            # At each inclusive prefix-power boundary the five prefix weights
            # reach their interval maximum simultaneously.
            boundary={h}
            for p,t in zip(primes,powers_at(l)):
                while t<h:
                    boundary.add(t);t*=p
            low=l
            for high in sorted(boundary):
                if low>high:continue
                fixed=[min(UNIT,divup(high*UNIT,t)) for t in powers_at(low)]
                vals=fixed+ws
                if sum(vals)+min((p-1)*w for p,w in zip((*primes,*uppers),vals))>6*UNIT:break
                low=high+1
            else:
                tally['weight']+=1;return
        if level==depth:
            tally['keep']+=1;sections[(a,b)].append((c,d));return
        for x,y in halves(a,b):
            for z,w in halves(c,d):recurse(x,y,z,w,level+1)
    start=monotonic()
    for a,b,runs in orig['sections']:
        for c,d in runs:
            recurse(a,b,c,d,0)
    # Align u ranges. Cells at distinct recursion depths can coexist.
    events=defaultdict(list)
    for (a,b),runs in sections.items():
        for span in runs:
            events[a].append((span,1));events[b+1].append((span,-1))
    act=Counter();rows=[];prev=None
    for x,ops in sorted(events.items()):
        if prev is not None and x>prev and act:
            merged=merge(act)
            if rows and rows[-1][1]+1==prev and rows[-1][2]==merged:rows[-1][1]=x-1
            else:rows.append([prev,x-1,merged])
        for it,sign in ops:
            act[it]+=sign
            if not act[it]:del act[it]
        prev=x
    result=dict(q5=fifth,fourth=fourth,depth=depth,scale=orig['scale'],counts=dict(tally),sections=rows)
    output=file.with_name(file.stem+f'-sharp{depth}.json')
    output.write_text(json.dumps(result,separators=(',',':')))
    print(fifth,depth,tally,'sections',len(rows),'projection',sum((F+b)//gap-(F+a-1)//gap for a,b,_ in rows),'time',round(monotonic()-start,2),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('files',nargs='+',type=Path);ap.add_argument('--depth',type=int,default=4)
    args=ap.parse_args()
    for f in args.files:refine(f,args.depth)
