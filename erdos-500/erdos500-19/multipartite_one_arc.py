"""Finite rigorous degree lower bounds for arbitrary one-cross-pair-deficient multipartite orgraphs."""
from functools import lru_cache
from math import comb
from collections import Counter
from pathlib import Path
import json,sys
from multipartite500 import parts,turan

@lru_cache(maxsize=100000)
def floorcost(left,right,h,den,distinguished):
    # All values are multiplied by den, including the correction -d at the source.
    H=h+den*distinguished
    d=max(left,min(right,(H+den-1)//den))
    return den*comb(d,2)-H*d

@lru_cache(maxsize=200000)
def chain(A,B,S,h,den,mark):
    # Dynamic program on remaining letters of the two topological word classes.
    @lru_cache(None)
    def visit(a,b,alive):
        if not a and not b:return 0 if not alive else 10**18
        vals=[]
        if a>int(alive and mark==0):vals.append(floorcost(b,b+S,h,den,0)+visit(a-1,b,alive))
        if b>int(alive and mark==1):vals.append(floorcost(a,a+S,h,den,0)+visit(a,b-1,alive))
        if alive and mark==0:vals.append(floorcost(b,b+S,h,den,1)+visit(a-1,b,False))
        if alive and mark==1:vals.append(floorcost(a,a+S,h,den,1)+visit(a,b-1,False))
        return min(vals)
    return visit(A,B,mark>=0)

def bound(w,src):
    n=sum(w);a=w[src];b=min(w[j] for j in range(len(w)) if j!=src)
    target=comb(n,3)-turan(n);I=sum(comb(c,3) for c in w);M=comb(n,2)-sum(comb(c,2) for c in w)
    constant=I+a+b-1
    if constant-1>=target:return ['internal',constant-1]
    # First test cheapest independent bounds, then strengthen by the two-part order.
    for mode in ('degrees','top','pairs'):
        for den in (1,2):
            hs=sorted(range(den*n+1),key=lambda h:abs(h*n-den*M))
            for h in hs:
                if den==2 and not h%2:continue
                tail=[(v-int(k==src))*floorcost(0,n-v,h,den,0)+(floorcost(0,n-v,h,den,1) if k==src else 0) for k,v in enumerate(w)]
                base=den*constant+h*M+sum(tail)
                if mode=='degrees':
                    if base>=den*target:return [mode,h,den,base]
                    continue
                pairs=[(0,1)] if mode=='top' else [(i,j) for i in range(len(w)) for j in range(i+1,len(w)) if (i,j)!=(0,1)]
                for i,j in pairs:
                    v=base-tail[i]-tail[j]+chain(w[i],w[j],n-w[i]-w[j],h,den,0 if i==src else 1 if j==src else -1)
                    if v>=den*target:return [mode,h,den,i,j,v]
    return ['open']

def main(n):
    cases=[];stats=Counter();remaining=[]
    for w in parts(n):
        if len(w)<2:continue
        for i,a in enumerate(w):
            if i and a==w[i-1]:continue
            result=bound(w,i);stats[result[0]]+=1
            cases.append([w,i,result])
            if result[0]=='open':remaining.append([w,i])
    dest=Path(__file__).resolve().parent/'one-arc-multipartite';dest.mkdir(exist_ok=True)
    (dest/f'{n}.json').write_text(json.dumps(dict(n=n,stats=stats,remaining=remaining,cases=cases),separators=(',',':')))
    print(n,dict(stats),'unresolved',remaining[:30],flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:main(int(arg))
