"""Look for a balanced directed triangle whose three vertices may be cloned together."""
from itertools import combinations,product
from pathlib import Path
from math import comb
import json,os,sys
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos963-sat-runtime'))
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Cadical195

def construct(t,offsets,marked=True):
    sizes=[t+x for x in offsets];n=sum(sizes);r=n-3*t
    if not all(x>0 for x in sizes):return
    parts=[];col=[];k=0;pool=IDPool()
    for j,x in enumerate(sizes):
        parts.append(list(range(k,k+x)));k+=x;col.extend([j]*x)
    V=range(n);L={(a,b):pool.id((a,b)) for a,b in combinations(V,2) if col[a]!=col[b]}
    def lit(a,b):return L[a,b] if a<b else -L[b,a]
    triangle=tuple(p[0] for p in parts);C=[]
    for i,j in combinations(range(3),2):
        for a,b in combinations(parts[i],2):
            for c,d in combinations(parts[j],2):
                cycle=[lit(a,c),lit(c,b),lit(b,d),lit(d,a)]
                C.append(cycle);C.append([-x for x in cycle])
    if marked:
        for i in range(3):
            a,b=triangle[(i+1)%3],triangle[(i+2)%3]
            for x in parts[i]:C.extend([[lit(x,a),lit(x,b)],[-lit(x,a),-lit(x,b)]])
        C.extend([[lit(triangle[i],triangle[(i+1)%3])] for i in range(3)])
    A=n//3;B=(n+1)//3;D=(n+2)//3
    wanted=A*B*D+comb(A,2)*B+comb(B,2)*D+comb(D,2)*A
    gap=comb(n,3)-wanted-sum(comb(s,3) for s in sizes)-t*len(L)+n*comb(t+1,2)
    assert gap in (0,1)
    cand=[(None,None)] if gap==0 else [(x,q) for p in parts for x in ([p[1]] if marked and len(p)>1 else [] if marked else [p[0]]) for q in [t-1,t+2]]
    for ex,q in cand:
        rows=list(C)
        for i in V:
            d=[lit(i,j) for j in V if col[i]!=col[j]]
            lo,hi=(q,q) if i==ex else (t,t+1)
            if lo>len(d):rows.append([]);break
            rows+=CardEnc.atleast(d,lo,vpool=pool,encoding=EncType.seqcounter).clauses
            if hi<len(d):rows+=CardEnc.atmost(d,hi,vpool=pool,encoding=EncType.seqcounter).clauses
        with Cadical195(bootstrap_with=rows) as sl:
            sl.conf_budget(100000);ans=sl.solve_limited()
            if ans is not True:continue
            model=set(sl.get_model())
        arcs={(a,b) if k in model else (b,a) for (a,b),k in L.items()}
        def check(vs):
            p=[col[x] for x in vs];e={(i,j) for i,x in enumerate(vs) for j,y in enumerate(vs) if (x,y) in arcs}
            h=set()
            for w in combinations(range(len(vs)),3):
                if len({p[x] for x in w})>1 and all(sum((x,y) in e for y in w)<=1 for x in w):
                    h.add(w)
            assert all(any(z not in h for z in combinations(q,3)) for q in combinations(range(len(vs)),4))
            s=len(vs);a=s//3;b=(s+1)//3;c=(s+2)//3
            assert len(h)==a*b*c+comb(a,2)*b+comb(b,2)*c+comb(c,2)*a
        check(list(V))
        if marked:
            for j in range(1,4):check(list(V)+list(triangle)*j)
        return dict(t=t,offsets=offsets,parts=parts,marked=triangle if marked else None,arcs=sorted(arcs),T=wanted)

if __name__=='__main__':
    base=Path(__file__).resolve().parent/'color-covers'/'equality-clones.json'
    results=[]
    for offsets in [(1,0,-1),(2,0,-1),(1,1,-1),(3,-1,-1),(2,0,0),(2,1,-1)]:
        for t in range(2,6):
            found=construct(t,offsets)
            if found:
                results.append(found);print(offsets,t,'witness',flush=True);break
        else:print(offsets,'no marked witness found',flush=True)
    base.write_text(json.dumps(results,separators=(',',':')))
