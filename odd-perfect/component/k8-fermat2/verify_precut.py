"""Independent replay of the coarse and sharp integer pruning before terminal enumeration."""
from pathlib import Path
from math import isqrt
from functools import lru_cache
from time import monotonic
import json

D=Path(__file__).resolve().parent
F=1<<32
A=F-1
G=A*F
S=(3,5,17,257,65537)
Q=10**7
def obj(path):return json.loads((D/path).read_text())
def grid(hi):
    a=1
    while a<=hi:
        b=min(hi,a+max(1,a//16)-1)
        yield a,b
        a=b+1
def prime(n):
    return n>2 and n%2==1 and all(n%d for d in range(3,isqrt(n)+1,2))
def ceildiv(a,b):return -((-a)//b)
def least(pred,lo):
    if pred(lo):return lo
    hi=lo+1
    while not pred(hi):lo,hi=hi,2*hi
    while hi-lo>1:
        m=(lo+hi)//2
        if pred(m):hi=m
        else:lo=m
    return hi
def coarse(a,b,c,d):
    pl,ph=F+a,F+b
    ql,qh=max(pl,F+ceildiv(G+c,b)),F+(G+d)//a
    if ql>qh:return False
    rl,rh=max(ql,1+ceildiv(A*pl*ql-3,d)),1+(A*ph*qh-3)//c
    if rl>rh:return False
    v=2*A*pl*ql*rl;w=2*A*ph*qh*rh
    inter=[(s,s) for s in S]+[(pl,ph),(ql,qh),(rl,rh)]
    bounds=[]
    for l,h in inter:
        e=least(lambda i:h**i>=v,1)
        bounds.append(min(Q,ceildiv(Q*w,l**e)))
    return sum(bounds)+min(w*(h-1) for w,(_,h) in zip(bounds,inter))>6*Q
def term(u):
    p=F+u
    return G*p*(p-1)-3*u
@lru_cache(131072)
def vertex(u,v):
    p=u+F;B=F*(p-1);q=(B+v,u);r=(B*v+term(u),u*v)
    return (2*A*p*q[0]*r[0],q[1]*r[1],tuple((s,1) for s in (*S,p))+(q,r))
def sharp(a,b,c,d):
    if a*a>G+d or c*c>term(b):return False
    if b*b>G+c or d*d>term(a) or c<3:return coarse(a,b,c,d)
    ac,ad,bc,bd=vertex(a,c),vertex(a,d),vertex(b,c),vertex(b,d)
    data=[(bd,ac)]*6+[(ad,bc),(ac,bd)]
    weights=[];penalties=[]
    top=[(s,1) for s in S]+[(F+b,1),ad[2][6],ac[2][7]]
    for i,((v,vd,ss),(w,wd,tt)) in enumerate(data):
        s,sd=ss[i]; t,td=tt[i]
        e=least(lambda i: v*sd**i<=vd*s**i,3)
        weight=min(Q,ceildiv(Q*w*td**e,wd*t**e))
        weights.append(weight);penalties.append(weight*(ceildiv(*top[i])-1))
    return sum(weights)+min(penalties)>6*Q
def halves(a,b):
    if a==b:return [(a,b)]
    m=(a+b)//2;return [(a,m),(m+1,b)]
def check():
    start=monotonic();open_boxes=[]
    for a,b in grid(2*F-1):
        if b-a<200 and not any(prime(F+u) for u in range(a,b+1)):continue
        for c,d in grid(F*(F+b-1)-1):
            if c==d and c%2==0:continue
            if a==b and ceildiv(G+c,a)*a>G+d:continue
            if coarse(a,b,c,d):open_boxes.append([a,b,c,d])
    assert open_boxes==obj('initial-boxes.json')
    print('coarse',len(open_boxes),'seconds',round(monotonic()-start,2),flush=True)
    active=[(i,max(1048577,a),b,max(4194305,c),d) for i,(a,b,c,d) in enumerate(open_boxes) if b>=1048577 and d>=4194305]
    stats=[]
    for depth in range(6):
        examined=len(active);active=[r for r in active if sharp(*r[1:])]
        stats.append(dict(depth=depth,examined=examined,retained=len(active)))
        print('depth',depth,'examined',examined,'retained',len(active),'seconds',round(monotonic()-start,2),flush=True)
        if depth<5:active=[(i,x,y,z,t) for i,a,b,c,d in active for x,y in halves(a,b) for z,t in halves(c,d)]
    expect=sorted((r['box_id'],r['u_lo'],r['u_hi'],r['v_lo'],r['v_hi']) for r in obj('sharp-cells-5.json'))
    assert sorted(active)==expect
    result=dict(original_retained=len(open_boxes),stages=stats,atomic_rectangles_match=True)
    (D/'precut-replay.json').write_text(json.dumps(result,indent=2)+'\n')
    print('PASS independent coarse and sharp replay',flush=True)
if __name__=='__main__':check()
