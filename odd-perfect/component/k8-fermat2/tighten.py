from pathlib import Path
from math import log2,ceil,prod
from collections import Counter
from functools import lru_cache
import sys,json,time,hashlib
here=Path(__file__).resolve().parent
oldargv=sys.argv[:];sys.argv[:]=['tighten','16'];sys.path.insert(0,str(here.parent/'k8-independent'))
from fermat_boxes import box as oldbox
sys.argv[:]=oldargv
S=(3,5,17,257,65537); F=2**32;A=F-1;G=F*A;H=G*(2*F-1)-3;Q=10**7
def T(u):return G*u*u+H*u+G*G
@lru_cache(maxsize=65536)
def corner(u,v):
    p=F+u; nq=F*u+G+v; nr=A*p*nq+(v-3)*u
    return (2*A*p*nq*nr,u*u*v,tuple((p0,1) for p0 in (*S,p))+((nq,u),(nr,u*v)))

def estimate(U,V,k):
    nd,dd,pr=U; p,q=pr[k]
    # The logarithm proposes e; both threshold comparisons are then exact.
    e=max(3,int((log2(nd)-log2(dd))/(log2(p)-log2(q)))-1)
    while nd*pow(q,e)>dd*pow(p,e): e+=1
    while e>3 and nd*pow(q,e-1)<=dd*pow(p,e-1):e-=1
    nd,dd,pr=V;p,q=pr[k]
    n,d=nd*pow(q,e)*Q,dd*pow(p,e)
    return min(Q,(n+d-1)//d)

def probe(a,b,c,d):
    if a*a>G+d or c*c>T(b):return 'empty'
    if b*b>G+c or d*d>T(a) or c<3:
        result=oldbox(a,b,c,d,Q)
        return 'original' if result is None or result[0]<=6*Q else 'open'
    ac=corner(a,c);ad=corner(a,d);bc=corner(b,c);bd=corner(b,d)
    vals=[estimate(bd,ac,i) for i in range(6)]
    vals.extend([estimate(ad,bc,6),estimate(ac,bd,7)])
    maxp=[*S,F+b, (ad[2][6][0]+ad[2][6][1]-1)//ad[2][6][1],
          (ac[2][7][0]+ac[2][7][1]-1)//ac[2][7][1]]
    return 'sharp' if sum(vals)+min(x*(p-1) for x,p in zip(vals,maxp))<=6*Q else 'open'

def split(a,b):
    m=(a+b)//2
    return [(a,b)] if a==b else [(a,m),(m+1,b)]

def main(depth):
    raw=json.loads((here/'residual-boxes-1048576-4194304.json').read_text())
    uc,vc=1048576,4194304
    active=[(i['box_id'],max(i['u_lo'],uc+1),i['u_hi'],max(i['v_lo'],vc+1),i['v_hi']) for i in raw]
    output=[];start=time.monotonic()
    for level in range(depth+1):
        count=Counter();keep=[]
        for row in active:
            r=probe(*row[1:]);count[r]+=1
            if r=='open':keep.append(row)
        ids=sorted(set(row[0] for row in keep))
        counts=dict(level=level,subcells=dict(count),remaining=len(keep),initial_boxes_with_cells=len(ids),projected_u=sum(b-a+1 for a,b in unite((r[1],r[2]) for r in keep)))
        output.append(counts);print(counts,flush=True)
        if level==depth:
            (here/f'sharp-cells-{depth}.json').write_text(json.dumps([dict(box_id=i,u_lo=a,u_hi=b,v_lo=c,v_hi=d) for i,a,b,c,d in keep],separators=(',',':')))
        else:
            active=[(i,aa,bb,cc,dd) for i,a,b,c,d in keep for aa,bb in split(a,b) for cc,dd in split(c,d)]
    (here/f'sharp-summary-{depth}.json').write_text(json.dumps(dict(elapsed=time.monotonic()-start,rounds=output),indent=2))
def unite(rows):
    result=[]
    for a,b in sorted(set(rows)):
        if result and a<=result[-1][1]+1:result[-1]=(result[-1][0],max(b,result[-1][1]))
        else:result.append((a,b))
    return result
if __name__=='__main__':main(int(sys.argv[1]))
