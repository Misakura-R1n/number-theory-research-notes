from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from grid_probe_counterexamples import prepare,rounded,valid,L

tiles=prepare()
def lp_tiles(N):
    n=len(tiles);lower=[];rhs=[];B=[];q=1 if N is None else 1+2/N
    for tile in tiles:
        x,y,a,b=tile;r=float((abs(a)+abs(b))/2)
        allowance=0 if N is None else 1/N
        B.extend([(r-allowance,float(L)-r+allowance)]*2)
    B.append((0,1))
    for i,j in combinations(range(n),2):
        axes=[(s*t[2],s*t[3]) for t in (tiles[i],tiles[j]) for s in (-1,1)]
        axes+=[(-v,u) for u,v in axes]
        best=None
        for u,v in axes:
            width=sum(abs(t[2]*u+t[3]*v)+abs(t[2]*v-t[3]*u) for t in (tiles[i],tiles[j]))/2
            dist=u*(tiles[i][0]-tiles[j][0])+v*(tiles[i][1]-tiles[j][1])
            if best is None or dist/width>best[0]:best=dist/width,u,v,width
        _,u,v,width=best
        a=np.zeros(2*n+1);a[2*i:2*i+2]=(-float(u),-float(v));a[2*j:2*j+2]=float(u),float(v);a[-1]=float(width)
        lower.append(a);rhs.append(0)
    target=np.zeros(2*n+1);target[-1]=-1
    sol=linprog(target,A_ub=lower,b_ub=rhs,bounds=B,method='highs')
    assert sol.success
    return [(F(round(sol.x[2*i]*10**11),10**11),F(round(sol.x[2*i+1]*10**11),10**11),t[2],t[3]) for i,t in enumerate(tiles)],sol.x[-1]

if __name__=="__main__":
    result=json.loads(Path("probe-obstruction.json").read_bytes())
    homes,core=lp_tiles(None)
    # The generator may be approximate. Every final integer witness is verified directly.
    poses=[homes]+[lp_tiles(n)[0] for n in (7066,7600,8200,8800,9400)]
    first=None;good=0;best=0;last=None
    for n in range(64,11001):
        candidates=[[tuple(round(n*q) for q in t) for t in model] for model in poses]
        candidates.append(rounded(tiles,n))
        picked=next((c for c in candidates if valid(c,n)),None)
        if picked:
            good+=1;best=n
            if first is None:last=picked
        elif first is None:first=n
    out=dict(core_estimate=core,models=[[[str(q) for q in tile] for tile in model] for model in poses],
             first_uncovered=first,last_contiguous_witness=last,passing_count=good,
             largest_covered=best,checked_through=11000)
    Path("probe-lp-obstruction.json").write_text(json.dumps(out,indent=2))
    print({k:v for k,v in out.items() if k not in ("models","last_contiguous_witness")})
