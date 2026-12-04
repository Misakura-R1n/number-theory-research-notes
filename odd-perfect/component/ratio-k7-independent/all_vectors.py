from fractions import Fraction
from math import prod
from functools import lru_cache
from pathlib import Path
import ast,json
from decimal import Decimal,getcontext
D=Path(__file__).resolve().parent
@lru_cache(maxsize=30000)
def pow(a,b):
    if b is None:return Fraction(a,a-1)
    return Fraction(a**(b+1)-1,(a-1)*a**b)
def sig(P,x):return prod(pow(p,e) for p,e in zip(P,x))
def floor(P,X):
    out=[]
    for p in P:
        e=1
        while p**(e+1)<X:e+=1
        out.append(e)
    return tuple(out)
def cert(P,x):
    R=prod(P);n=prod(p**v for p,v in zip(P,x))
    sg=prod((p**(v+1)-1)//(p-1) for p,v in zip(P,x))
    X=min(p**(v+1) for p,v in zip(P,x))
    gaps=[2*(n//q)-prod((p**(v+1-(p==q))-1)//(p-1) for p,v in zip(P,x)) for q in P]
    assert X>=R and sg>=2*n and min(gaps)>0
    return dict(exponents=x,R=R,X=X,ratio=str(Fraction(X,R)),n=n,sigma=sg,nondef_numerator=sg-2*n,deficiency=gaps)
def frontier(P):
    R=prod(P);L=floor(P,R);boxes=[(L,(None,)*len(P))]
    mins=set();ans=[];calls=0
    while boxes:
        lo,hi=boxes.pop();calls+=1
        z=sig(P,hi)
        if z<2 or z==2 and None in hi:continue
        a=[l if u is None else u for l,u in zip(lo,hi)]
        while sig(P,a)<2:
            for i,u in enumerate(hi):
                if u is None:a[i]+=1
        # Move down to a coordinatewise minimal nondeficient point within this box.
        for i in range(len(P)):
            while a[i]>lo[i]:
                a[i]-=1
                if sig(P,a)<2:a[i]+=1;break
        a=tuple(a)
        # Some points minimal in a restricted box are dominated by points found elsewhere.
        if a not in mins:
            mins.add(a)
            if all(sig(P,a[:i]+(v-1,)+a[i+1:])<2 for i,v in enumerate(a)):
                ans.append(cert(P,a))
        # Partition everything below the discovered upper orthant, without overlap.
        for i,v in enumerate(a):
            if v>lo[i]:
                boxes.append((a[:i]+lo[i:],hi[:i]+(v-1,)+hi[i+1:]))
    return dict(P=P,D=R-2*prod(p-1 for p in P),floor=L,boxes=calls,points=len(mins),primitive=ans)
def main():
    records=[]
    for s in (D/'supports.log').read_text().splitlines():
        if not s.startswith('S '):continue
        P=tuple(ast.literal_eval(s[2:s.rindex(']')+1]))
        record=frontier(P);records.append(record)
        print(P,record['boxes'],len(record['primitive']),[v['ratio'] for v in record['primitive']],flush=True)
    (D/'frontier.json').write_text(json.dumps(records,indent=2)+'\n')
if __name__=='__main__':main()
