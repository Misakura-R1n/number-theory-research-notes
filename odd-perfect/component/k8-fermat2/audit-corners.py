"""Check monotonicity and directed weights against independent rational evaluations."""
from fractions import Fraction as Q
from math import prod
from random import Random
from pathlib import Path
import json
import tighten as c
rng=Random(20261204)
raw=json.loads((Path(__file__).parent/'residual-boxes-1048576-4194304.json').read_text())
nboxes=0;nweights=0
def exact_vals(u,v):
    p=c.F+u
    q=c.F+Q(c.G+v,u)
    r=1+(c.A*p*q-3)/v
    R=c.A*p*q*r
    return 2*R,(*c.S,p,q,r)
for z in raw:
    a=max(z['u_lo'],1048577);b=z['u_hi'];l=max(z['v_lo'],4194305);h=z['v_hi']
    if b*b>c.G+l or h*h>c.T(a):continue
    nboxes+=1
    ac=c.corner(a,l);ad=c.corner(a,h);bc=c.corner(b,l);bd=c.corner(b,h)
    cuts=[(bd,ac)]*6+[(ad,bc),(ac,bd)]
    numerators=[c.estimate(u,v,i) for i,(u,v) in enumerate(cuts)]
    for rep in range(4):
        x=rng.randint(a,b);y=rng.randint(l,h);N,ps=exact_vals(x,y)
        for i,p in enumerate(ps):
            e=3;t=p**3
            while t<N:t*=p;e+=1
            w=N/t
            assert Q(numerators[i],c.Q)>=w,(x,y,p,e)
            nweights+=1
            for ee in {max(e-1,3),e,e+1}:
                val=N/(p**ee)
                def v(cc):
                    n,d,pp=cc
                    return Q(n,d)*Q(pp[i][1],pp[i][0])**ee
                assert v(cuts[i][0])<=val<=v(cuts[i][1]),(x,y,p,ee)
print('all endpoints checked',nboxes,nweights)
