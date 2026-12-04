"""Exact replay of the regular-matrix cover bound at all orders."""

from fractions import Fraction as F
from math import comb
from pathlib import Path
import json


def unpack(data, mode, cut):
    v=list(map(F,data))
    assert len(v)==7 and min(v[2],v[5],v[6])>=0
    assert v[0]+v[2]<=0 and v[3]+v[5]<=0
    objective=v[0]+v[3]+(v[1]+v[4])/2-(v[6]*cut if mode=='small' else 0)
    return v,objective


def numerator(v,k,x,marked,mode,cut,eta):
    highprice=(1 if k==0 else 0) if mode=='small' else cut-4*eta
    a,b,d=v[3*k:3*k+3]
    return a+b*x+d*(1-2*x)**3-marked*v[6]*highprice


def check_finite(data,odd=False):
    keys=sorted(map(int,data));assert keys==list(range(3,max(keys)+1,2 if odd else 1))
    for key in keys:
        order=key if odd else 2*key;scale=F(order,2);top=order//2
        for mode in (('small',) if odd else ('small','large')):
            cut=F(0) if odd else F(1,16)
            cert=data[str(key)] if odd else data[str(key)][mode]
            v,obj=unpack(cert,mode,cut)
            if odd:obj-=(v[1]+v[4])/(2*order**2)
            target=order*top*(order-top)-order*(order**2-1)//6
            assert obj*scale**3>target-1,(order,mode,obj)
            # For z >= w, the right side is independent of w, so the two
            # running maxima suffice to check every pair in this triangle.
            for big in [0,1]:
                best=[None,None]
                for i in range(1,top+1):
                    z=F(2*i,order);hi=int(z==1)
                    part=numerator(v,1-big,z,hi,mode,cut,0)/z**2
                    if best[hi] is None or part>best[hi]:best[hi]=part
                    for small,peak in enumerate(best):
                        if peak is None:continue
                        residual=2/z-numerator(v,big,z,hi,mode,cut,0)/z**2-peak
                        if mode=='large' and hi and small:residual-=v[6]
                        assert residual>=0,(order,mode,big,i,small,residual)
    return max(keys)


def bernstein(poly,u,w):
    from sympy import Poly
    p=Poly(poly,u,w);m,n=p.degree(u),p.degree(w)
    coeff={key:F(val) for key,val in p.terms()}
    return [[sum(c*F(comb(i,k),comb(m,k))*F(comb(j,l),comb(n,l))
                 for (k,l),c in coeff.items() if k<=i and l<=j)
             for j in range(n+1)] for i in range(m+1)]


def splits(col):
    left=[];right=[]
    while col:
        left.append(col[0]);right.append(col[-1]);col=[(x+y)/2 for x,y in zip(col,col[1:])]
    return left,list(reversed(right))


def certify(box,depth=0):
    if min(min(line) for line in box)>=0:return 1
    assert depth<40,'Bernstein positivity not certified'
    # Alternate axes. Transposing both children switches the next split axis.
    pieces=[splits(line) for line in box]
    return sum(certify(list(zip(*(part[side] for part in pieces))),depth+1) for side in (0,1))


def check_continuous(data,start):
    from sympy import symbols
    u,w=symbols('u w');eta=F(1,50);q=1-eta;cut=F(1,10)
    leaves=0
    for mode in ('small','large'):
        v,obj=unpack(data[mode],mode,cut)
        assert obj>=F(2,3)+max(F(1,3*start**2),F(1,15000)),(mode,obj,float(obj-F(2,3)))
        assert v[1]+v[4]<=4
        for big in (0,1):
            for big_hi,small_hi in [(0,0),(1,0),(1,1)]:
                z=q+(1-q)*u if big_hi else q*u
                if not big_hi:
                    t=z*w
                    # Divide the common z^2 factor before certification.
                    residual=2*z*w**2-numerator(v,big,z,0,mode,cut,eta)*w**2-numerator(v,1-big,t,0,mode,cut,eta)
                else:
                    t=q+(z-q)*w if small_hi else q*w
                    residual=2*z*t**2-numerator(v,big,z,1,mode,cut,eta)*t**2-numerator(v,1-big,t,small_hi,mode,cut,eta)*z**2
                    if mode=='large' and small_hi:residual-=v[6]*z**2*t**2
                leaves+=certify(bernstein(residual,u,w))
        print('continuous',mode,'excess',float(obj-F(2,3)))
    return leaves


if __name__=='__main__':
    here=Path(__file__).resolve().parent
    top=check_finite(json.loads((here/'regular-dual-finite.json').read_text()))
    oddtop=check_finite(json.loads((here/'regular-dual-odd.json').read_text()),odd=True)
    assert oddtop==2*top+1
    print('finite rational duals verified through orders',2*top,'and',oddtop,flush=True)
    leaves=check_continuous(json.loads((here/'regular-dual-continuous.json').read_text()),top+1)
    print('continuous rational duals verified on',leaves,'Bernstein boxes')
