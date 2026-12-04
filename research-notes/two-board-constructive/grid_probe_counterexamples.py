"""Exact finite obstructions for the 17-square grid-probe criterion."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from math import radians,tan
import json

L=F(4661,1000)
U=F(4675531,1000000)
H=F(99,70)
Q=10**11


def prepare():
    raw=json.loads(Path("square-17.json").read_bytes())
    side=F(raw["s"])
    tiles=[]
    for x,y,angle in raw["squares"]:
        t=F(round(Q*tan(radians(angle)/2)),Q)
        a=(1-t*t)/(1+t*t)
        b=2*t/(1+t*t)
        x,y=(F(round(Q*float(F(str(v))*U/side)),Q) for v in (x,y))
        r=(abs(a)+abs(b))/2
        assert a*a+b*b==1 and min(x,U-x,y,U-y)>=r
        tiles.append((x,y,a,b))
    for i,j in combinations(tiles,2):
        def separates(i,j):
            dx,dy=i[0]-j[0],i[1]-j[1]
            for a,b in ((i[2],i[3]),(-i[3],i[2])):
                if 2*abs(a*dx+b*dy)>=1+abs(a*j[2]+b*j[3])+abs(b*j[2]-a*j[3]):
                    return True
            return False
        assert separates(i,j) or separates(j,i)
    return tiles


def rounded(tiles,N):
    k=min(1,(L-H+F(2,N))/(U-H))
    return [tuple(round(N*v) for v in (L/2+k*(x-U/2),L/2+k*(y-U/2),a,b))
            for x,y,a,b in tiles]


def valid(rows,N):
    for x,y,a,b in rows:
        width=abs(a)+abs(b)
        if (abs(a*a+b*b-N*N)>6*N or any(width>2*v+4 or
            1000*width>2*4661*N-2000*v+4000 for v in (x,y))):
            return False
    for i,j in combinations(rows,2):
        dx,dy=i[0]-j[0],i[1]-j[1]
        dot=abs(i[2]*j[2]+i[3]*j[3])
        cross=abs(i[2]*j[3]-i[3]*j[2])
        def sep(v,w):
            norm=w[2]*w[2]+w[3]*w[3]
            dist=max(abs(v[2]*dx+v[3]*dy),abs(v[3]*dx-v[2]*dy))
            return 2*dist*norm>=N*(N-32)*(norm+dot+cross)
        if not(sep(i,j) or sep(j,i)):return False
    return True


if __name__=="__main__":
    tiles=prepare()
    first_fail=None
    passing=[]
    for n in range(64,10001):
        rows=rounded(tiles,n)
        if valid(rows,n):passing.append(n)
        elif first_fail is None:first_fail=n
    result={"source_U":str(U),"rational_source":[[str(x) for x in q] for q in tiles],
            "first_failed_template":first_fail,"checked_through":10000,
            "passing_count":len(passing),"last_passing":passing[-1],
            "last_contiguous_witness":rounded(tiles,first_fail-1)}
    Path("probe-obstruction.json").write_text(json.dumps(result,indent=2))
    print({k:v for k,v in result.items() if k not in ("rational_source","last_contiguous_witness")})
