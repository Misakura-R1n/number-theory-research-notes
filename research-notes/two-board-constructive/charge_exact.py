from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from math import lcm
import json

J=json.loads(Path("R071-certificate.json").read_bytes())
L=F(J["L"])
D=J["coordinate_denominator"]
LD=int(D*L)
PTS=[]
for x,y,w in J["point_orbits"]:
    orbit=sorted({(a,b) for u,v in [(x,y),(y,x)] for a in [u,LD-u] for b in [v,LD-v]})
    PTS.extend((a,b,w) for a,b in orbit)


def fee(T,x,y,t):
    A=L/T
    m,n=t.numerator,t.denominator
    c,s,v=n*n-m*m,2*m*n,n*n+m*m
    r=A*(c+s)/(2*v)
    if not all(r <= p <= L-r for p in (x,y)):
        return None
    k=lcm(x.denominator,y.denominator,D)
    kx,ky=int(k*x),int(k*y)
    rhs=A.numerator*v*k
    scale=2*A.denominator
    selected=[]
    for px,py,w in PTS:
        dx=px*(k//D)-kx
        dy=py*(k//D)-ky
        # Closed capture maximizes charge even for a site on a tile's edge.
        selected.append(scale*max(abs(c*dx+s*dy),abs(c*dy-s*dx))<=rhs)
    cost=sum(w for accept,(_,_,w) in zip(selected,PTS) if accept)
    for feature in J["threshold_orbits"]:
        for ids in feature["sets"]:
            mask=sum(1<<j for j,site in enumerate(ids) if selected[site])
            if "winning_masks" in feature:
                hit=any(mask&w==w for w in feature["winning_masks"])
            else:
                coeff=feature.get("coefficients",[1]*len(ids))
                hit=sum(c for j,c in enumerate(coeff) if mask>>j&1)>=feature["threshold"]
            cost+=feature["weight"]*hit
    return cost,min(x,y,L-x,L-y)/A,F(c+s,v)


if __name__=="__main__":
    data=json.loads(Path("R071-frontier_witnesses.json").read_bytes())
    src=data["anchor"]
    poses=[("public anchor",*[F(src[k]) for k in ("cx","cy","t")])]
    best={}
    for line in Path("charge-search.log").read_text().splitlines():
        kind,i,cost,x,y,t=map(int,line.split())
        best[kind]=[f"search {kind}",F(x,10**8),F(y,10**8),F(t,10**6)]
    poses+=list(best.values())
    for name,x,y,t in poses:
        result=fee(F(4661,1000),x,y,t)
        print(name,x,y,t,result)
