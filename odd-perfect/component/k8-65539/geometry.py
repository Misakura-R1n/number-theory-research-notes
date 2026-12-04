"""Exact corner and divisor geometry for normalized gap 1, original gap 3."""
import sys,json,math,hashlib,time
from functools import lru_cache
from math import prod,log2,isqrt
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
S=(3,5,17,257,65539)
F=2*prod(p-1 for p in S)//3
A=prod(S)//3
assert F==A+1 and prod(S)==3*A
G=F*A
K=10**8
def T(u):
    return G*(F+u)*(F+u-1)-u

@lru_cache(65536)
def corner(u,v):
    p=F+u
    nq=F*u+G+v
    nr=A*p*nq+(v-1)*u
    return 6*A*p*nq*nr,u*u*v,tuple((s,1) for s in (*S,p))+((nq,u),(nr,u*v))

def weight(low,high,i):
    z,w,s=low; p,q=s[i]
    e=max(3,int((log2(z)-log2(w))/(log2(p)-log2(q)))-1)
    while z*q**e>w*p**e:
        e+=1
    while e>3 and z*q**(e-1)<=w*p**(e-1):
        e-=1
    z,w,s=high; p,q=s[i]
    n=z*q**e*K; d=w*p**e
    return min(K,(n+d-1)//d)

def bounds(a,b,c,d):
    if a*a>G+d or c*c>T(b):
        return 'order'
    if b*b<=G+c and d*d<=T(a):
        ac=corner(a,c); ad=corner(a,d); bc=corner(b,c); bd=corner(b,d)
        vals=[weight(bd,ac,i) for i in range(6)]+[weight(ad,bc,6),weight(ac,bd,7)]
        mx=(*S,F+b,(ad[2][6][0]+ad[2][6][1]-1)//ad[2][6][1],
            (ac[2][7][0]+ac[2][7][1]-1)//ac[2][7][1])
    else:
        lo=F+a; hi=F+b
        qlo=max(lo+2,F+(G+c+b-1)//b);qhi=F+(G+d)//a
        if qhi<qlo:return 'order'
        rlo=max(qlo+2,1+(A*lo*qlo-1+d-1)//d); rhi=1+(A*hi*qhi-1)//c
        if rhi<rlo:return 'order'
        zlo=6*A*lo*qlo*rlo;zhi=6*A*hi*qhi*rhi
        low=(zlo,1,tuple((p,1) for p in (*S,hi,qhi,rhi)))
        high=(zhi,1,tuple((p,1) for p in (*S,lo,qlo,rlo)))
        vals=[weight(low,high,i) for i in range(8)]; mx=(*S,hi,qhi,rhi)
    return 'sharp' if sum(vals)+min(v*(p-1) for v,p in zip(vals,mx))<=6*K else 'open'

def split(a,b):
    if a==b:return [(a,b)]
    m=(a+b)//2
    return [(a,m),(m+1,b)]
def unite(rows):
    intervals=[]
    for a,b in sorted(set(rows)):
        if intervals and a<=intervals[-1][1]+1:
            intervals[-1]=(intervals[-1][0],max(b,intervals[-1][1]))
        else: intervals.append((a,b))
    return intervals
def merge(rows,axis):
    groups={}
    for a,b,c,d in rows:
        key=(a,b) if axis==0 else (c,d);val=(c,d) if axis==0 else (a,b)
        groups.setdefault(key,[]).append(val)
    return sorted(k+v if axis==0 else v+k for k,vs in groups.items() for v in unite(vs))

def initialize():
    path=root.parent/'k8-17'/'geo-65539-12.json'
    geo=json.loads(path.read_text())
    assert geo['q5']==S[-1] and geo['gap']==3
    rows=[]
    for a,b,rr in geo['sections']:
        a=(a+2)//3;b//=3
        if a>b:continue
        for c,d in rr:
            c=(c+2)//3; d//=3
            while c<=d:
                e=min(d,c+max(1,c//12)-1)
                rows.append((a,b,c,e));c=e+1
    return rows,hashlib.sha256(path.read_bytes()).hexdigest()
def run(depth):
    rows,sha=initialize();summary=[]; t=time.monotonic()
    for k in range(depth+1):
        cc=Counter(); keep=[]
        for r in rows:
            key=bounds(*r)
            cc[key]+=1
            if key=='open':keep.append(r)
        ur=unite((r[0],r[1]) for r in keep);vr=unite((r[2],r[3]) for r in keep)
        info=dict(level=k,status=cc,u_size=sum(b-a+1 for a,b in ur),v_size=sum(d-c+1 for c,d in vr))
        print(info,flush=True);summary.append(info)
        if k==depth:
            for _ in range(2):keep=merge(merge(keep,0),1)
            (root/f'boxes-{depth}.json').write_text(json.dumps(keep,separators=(',',':')))
            (root/f'geometry-{depth}.json').write_text(json.dumps(dict(source_sha256=sha,rounds=summary,merged=len(keep),elapsed=time.monotonic()-t),indent=2)+'\n')
            break
        rows=[(aa,bb,cc,dd) for a,b,c,d in keep for aa,bb in split(a,b) for cc,dd in split(c,d)]
if __name__=='__main__':run(int(sys.argv[1]))
