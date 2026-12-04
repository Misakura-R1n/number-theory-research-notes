from itertools import combinations
from pathlib import Path
from time import perf_counter
import sys,os,argparse
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos963-sat-runtime'))
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Cadical195
P=list(combinations(range(17),2));T=list(combinations(range(17),3))

def make(mask,r,R=None,full=True):
    pool=IDPool();v=range(17);rows=[]
    L=[{p:pool.id((i,p)) for p in P} for i in range(2)]
    Rvars=[pool.id(('R',i)) for i in v]
    def atleast(vals,bound):
        if bound>0:rows.extend(CardEnc.atleast(list(vals),int(bound),vpool=pool,encoding=EncType.totalizer).clauses)
    def atmost(vals,bound):
        if bound<len(vals):rows.extend(CardEnc.atmost(list(vals),int(bound),vpool=pool,encoding=EncType.totalizer).clauses)
    d=[0]*17
    for j,t in enumerate(T):
        if not mask>>j&1:continue
        for x in t:d[x]+=1
        for layer in L:rows.append([-layer[p] for p in combinations(t,2)])
    for a,b in P:rows.append([-Rvars[a],-Rvars[b],-L[0][a,b],-L[1][a,b]])
    if R is None:
        atleast(Rvars,r);atmost(Rvars,r)
    else:
        for i in v:rows.append([Rvars[i] if i in R else -Rvars[i]])
    if full:
        # New degrees are both >=91. Their sum is 169+r, hence exact possibilities.
        for layer in L:
            atleast(layer.values(),91-r);atmost(layer.values(),78)
        atleast(list(L[0].values())+list(L[1].values()),169-r)
        for x in v:
            vals=[layer[p] for layer in L for p in P if x in p]+[Rvars[x]]
            atleast(vals,89-d[x])
    return rows

def main():
    p=argparse.ArgumentParser();p.add_argument('seed',type=int);p.add_argument('r',type=int);p.add_argument('--fixed',action='store_true');p.add_argument('--budget',type=int,default=20000)
    a=p.parse_args();s=Path('../high16-seeds/level-17-high16.txt').read_text().splitlines()[a.seed];mask=int(s,16)
    R=set(range(a.r)) if a.fixed else None
    rows=make(mask,a.r,R);t=perf_counter()
    with Cadical195(bootstrap_with=rows) as solver:
        solver.conf_budget(a.budget);out=solver.solve_limited()
        print(a.seed,a.r,'fix',a.fixed,'result',out,'time',round(perf_counter()-t,2),'stats',solver.accum_stats())
if __name__=='__main__':main()
