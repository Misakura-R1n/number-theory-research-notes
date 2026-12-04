from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd,isqrt
from pathlib import Path
import json, time
import mpmath as mp
mp.mp.dps=190
V=10**40; DEN=10**150
HERE=Path(__file__).resolve().parent

def mul(a,b,d):
    x,y=a;u,v=b
    return (x*u-d*y*v,x*v+y*u)
def power(a,k,d):
    b=(1,0)
    for _ in range(k): b=mul(a,b,d)
    return b
def squarefree(n):
    return all(n%(p*p) for p in range(2,isqrt(n)+1))
def make_forms():
    forms={}
    for base in range(1,31):
        if not squarefree(base):continue
        d=base**3
        choices=[(u,v) for u in range(1,7) for v in range(1,7) if gcd(u,v)==1]
        tiny=[(u,v) for u,v in choices if max(u,v)<=3]
        seeds=[(z,k,None) for z in choices for k in (4,5)]
        seeds += [(z,4,w) for z in tiny for w in tiny if z!=w]
        for z,k,w in seeds:
            real,imag=power(z,k,d)
            if w:real,imag=mul((real,imag),power(w,5,d),d)
            A,B=abs(real),abs(imag)
            if A*B and gcd(A,d*B)==1:
                forms.setdefault((d,A,B),(z,k,w))
    return forms

def cf(a,b):
    while b:
        q=a//b
        yield q
        a,b=b,a-q*b
def conv(digits):
    x,y=0,1;z,w=1,0
    for a in digits:
        x,y=y,a*y+x;z,w=w,a*w+z
        yield y,w
def value(d,A,B,u,v):
    return (A*u-3*d*B*v)*u*u + (-3*d*A*u+d*d*B*v)*v*v

def impossible(d,A,B):
    for m in (2,3,4,7,9,13,19):
        if not any(value(d,A,B,u,v)%m==1 for u in range(m) for v in range(m)):
            return m
    return 0

def pairs(d,A,B):
    theta=mp.atan2(mp.mpf(B)*mp.sqrt(d),mp.mpf(A))
    pts=set(); intervals=[]; nr=0
    for k in range(3):
        x=mp.sqrt(d)*mp.cot((mp.pi/2-theta+k*mp.pi)/3)
        m=int(mp.floor(x*DEN))
        low,high=Fraction(m-1,DEN),Fraction(m+2,DEN)
        assert value(d,A,B,low.numerator,low.denominator)*value(d,A,B,high.numerator,high.denominator)<0
        intervals.append((low,high))
        # Width is far smaller than the separation bound sqrt(3*d)/2.
        for v in range(1,11):
            floorlow=low.numerator*v//low.denominator
            floorhigh=high.numerator*v//high.denominator
            for u in range(floorlow-6,floorhigh+8):pts.add((u,v))
        digits=[]
        for a,b in zip(cf(low.numerator,low.denominator),cf(high.numerator,high.denominator)):
            if a!=b:break
            digits.append(a)
        cs=list(conv(digits))
        if not cs or cs[-1][1]<=V:
            z=low.limit_denominator(V)
            assert low<z<high and value(d,A,B,z.numerator,z.denominator)==0,(d,A,B,k)
            fd=list(cf(z.numerator,z.denominator))
            cs=list(conv(fd))+list(conv(fd[:-1]+[fd[-1]-1,1]))
            nr+=1
        for u,v in cs:
            if v>V: continue
            pts.add((u,v))
    assert all(hi<rlo or rhi<lo for idx,(lo,hi) in enumerate(intervals) for rlo,rhi in intervals[:idx])
    if A==1:pts.add((1,0))
    return pts,nr

def main():
    forms=make_forms(); counts={}; hits=[];tests=0;tested=0;rational_roots=0;best=None
    start=time.monotonic()
    for (d,A,B),seed in forms.items():
        obs=impossible(d,A,B)
        if obs:
            counts[str(obs)]=counts.get(str(obs),0)+1;continue
        tested+=1
        pts,r=pairs(d,A,B);rational_roots+=r
        for u,v in pts:
            if gcd(u,v)>1: continue
            f=value(d,A,B,u,v)
            if f==0:continue
            tests+=1;F=abs(f)
            x=B*(u**3-3*d*u*v*v)+A*(3*u*u*v-d*v**3)
            if not x:continue
            n=d*x*x
            if n>10**25 and (best is None or F<best[0]):
                best=(F,d,A,B,u,v,n)
            if F==1:
                assert n+1==(A*A+d*B*B)*(u*u+d*v*v)**3
                hits.append(dict(D=d,A=A,B=B,u=u,v=v,x=x,n=n,source=seed))
    data=dict(base_limit=30,denominator_limit=V,forms=len(forms),local_obstructions=counts,analyzed_forms=tested,rational_roots=rational_roots,exact_cubic_values=tests,positive_hits=hits,least_absolute_real_part_among_tested_n_above_cut=best,seconds=round(time.monotonic()-start,3))
    (HERE/'result.json').write_text(json.dumps(data,indent=2)+'\n')
    print(data)
if __name__=='__main__':main()
