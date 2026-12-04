from fractions import Fraction
from math import prod,log
from pathlib import Path
import json
PFX=(3,5,17,257,65537)
r=prod(PFX);f=2*prod(p-1 for p in PFX);assert f-r==1
D=3
L=r*27*(r-1)**3+1; U=108*r**3*f**3
breaks={L,U+1}
for p in PFX:
    t=p
    while t<2*L:t*=p
    while t<=2*U:
        b=t//2+1
        if L<b<=U:breaks.add(b)
        t*=p
out=[]
for a,b in zip(sorted(breaks),sorted(breaks)[1:]):
    b-=1
    T=[]
    for p in PFX:
        t=p
        while t<2*a:t*=p
        assert t>=2*b and t//p<2*a
        T.append(t)
    c=2*(sum(Fraction(1,t) for t in T)+min(Fraction(p-1,t) for p,t in zip(PFX,T)))
    # Need c*R + 8*r^4/R <= 4. This function is increasing at R >= L:
    # c >= 2/(3*2R) and 8*r^4/R <= 8/27*(r/(r-1))^3 < 1/3.
    def good(x):return c*x*x-4*x+8*r**4<=0
    if not good(a):continue
    if good(b):t=b
    else:
        lo,hi=a,b
        while hi-lo>1:
            mid=(lo+hi)//2
            if good(mid):lo=mid
            else:hi=mid
        t=lo
    out.append([a,t])
report=dict(prefix=PFX,lower=L,upper=U,breaks=len(breaks)-1,pruned=out,
    log_fraction=sum(log((b+1)/a) for a,b in out)/log((U+1)/L),
    integer_fraction=sum(b-a+1 for a,b in out)/(U-L+1))
Path('fermat3-balanced-radical.json').write_text(json.dumps(report,indent=2)+'\n')
print('bits',L.bit_length(),U.bit_length(),'pieces',len(breaks)-1,'pruned',len(out),'relative loglength',report['log_fraction'],'ordinary length',report['integer_fraction'])
