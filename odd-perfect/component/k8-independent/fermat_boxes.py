from math import prod,log,ceil
from collections import Counter
from pathlib import Path
from fractions import Fraction
from sympy import nextprime
import json,sys,time
S=(3,5,17,257,65537);R0=prod(S);F0=R0+1;D=3;G=F0*(F0-1)
scale=int(sys.argv[1]); # relative step 1/scale
def ranges(upper):
    x=1
    while x<=upper:
        n=max(x+1,x+x//scale)
        yield x,min(upper,n-1)
        x=n
def divup(x,y):return (x+y-1)//y
def bounds0(plo,phi,Rlo,Rhi):
    # The first exponent at which phi^e reaches 2Rlo lower-bounds every possible exponent.
    x=phi;e=1
    while x<2*Rlo:x*=phi;e+=1
    return min(Fraction(1),Fraction(2*Rhi,plo**e))
def uweight(plo,phi,Rlo,Rhi,Q):
    # Fixed point ceiling allows the elimination test itself to use only integer arithmetic.
    e=1; x=phi
    while x<2*Rlo:x*=phi;e+=1
    return min(Q,divup(2*Rhi*Q,plo**e))
def box(a,b,c,d,Q):
    plo,phi=F0+a,F0+b
    qlo=F0+divup(G+c,b);qhi=F0+(G+d)//a
    if qhi<plo:return None
    qlo=max(qlo,plo)
    rlo=1+divup(R0*plo*qlo-D,d);rhi=1+(R0*phi*qhi-D)//c
    if rhi<qlo:return None
    rlo=max(rlo,qlo)
    Rlo=R0*plo*qlo*rlo;Rhi=R0*phi*qhi*rhi
    ws=[uweight(p,p,Rlo,Rhi,Q) for p in S]
    vals=[uweight(plo,phi,Rlo,Rhi,Q),uweight(qlo,qhi,Rlo,Rhi,Q),uweight(rlo,rhi,Rlo,Rhi,Q)]
    penalty=min([(p-1)*w for p,w in zip(S,ws)]+[(p-1)*w for p,w in zip((phi,qhi,rhi),vals)])
    return sum(ws)+sum(vals)+penalty, Rlo,Rhi
def main():
    Q=10**7; cts=Counter(); measure=Counter(); cart=Counter(); examples=[];min_a=None
    t=time.monotonic()
    for a,b in ranges(2*F0-1):
        if b-a<200 and int(nextprime(F0+a-1))>F0+b:continue
        for c,d in ranges(F0*(F0+b-1)-1):
            if c==d and not c%2:continue
            if a==b and c+((-G-c)%a)>d:continue
            out=box(a,b,c,d,Q)
            if out is None:continue
            u,l,h=out; key='excluded' if u<=6*Q else 'remain'
            cts[key]+=1;measure[key]+=log((b+1)/a)*log((d+1)/c);cart[key]+=(b-a+1)*(d-c+1)
            if key=='remain' and len(examples)<3:examples.append([a,b,c,d,u/Q,l,h])
    rep=dict(scale=scale,count=dict(cts),log_measure=dict(measure),integer_cartesian_box_volume=dict(cart),examples=examples,seconds=round(time.monotonic()-t,2))
    Path(f'fermat-box-{scale}.json').write_text(json.dumps(rep,indent=2)+'\n');print(rep)
if __name__=='__main__':main()
