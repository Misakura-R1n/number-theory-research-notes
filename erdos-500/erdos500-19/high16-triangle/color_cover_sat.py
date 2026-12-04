from itertools import combinations
from pathlib import Path
from time import perf_counter
import os,sys
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos963-sat-runtime'))
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Cadical195
def problem(mask,sizes=None):
    v=range(16);P=list(combinations(v,2));T=list(combinations(v,3));pool=IDPool();c=[[pool.id((x,k)) for k in range(3)] for x in v]
    f={p:pool.id(('f',p)) for p in P};rows=[];degrees=[0]*16
    for x in v:rows.append(c[x]);rows.extend([[-i,-j] for i,j in combinations(c[x],2)])
    rows.append([c[0][0]]) # color names are otherwise interchangeable (specific sizes are permuted externally)
    for j,t in enumerate(T):
        if not mask>>j&1:continue
        live=pool.id(('t',t));ps=list(combinations(t,2));rows.append([f[p] for p in ps]+[live])
        for x in t:degrees[x]+=1
        for a,b in ps:
            for k in range(3):rows.append([-live,-c[a][k],-c[b][k]])
    rows+=CardEnc.atmost(f.values(),34,vpool=pool,encoding=EncType.totalizer).clauses
    for x in v:
        rows+=CardEnc.atmost([f[p] for p in P if x in p],degrees[x]-57,vpool=pool,encoding=EncType.seqcounter).clauses
    for k in range(3):
        group=[c[x][k] for x in v]
        if sizes:rows+=CardEnc.equals(group,sizes[k],vpool=pool,encoding=EncType.seqcounter).clauses
        else:
            rows+=CardEnc.atleast(group,4,vpool=pool,encoding=EncType.seqcounter).clauses
            rows+=CardEnc.atmost(group,8,vpool=pool,encoding=EncType.seqcounter).clauses
    return rows,c,f
if __name__=='__main__':
    i=int(sys.argv[1]);budget=int(sys.argv[2]);mask=int(Path('../../erdos500-17/level-16.txt').read_text().splitlines()[i],16)
    rows,c,f=problem(mask,(4,4,8));t=perf_counter()
    with Cadical195(bootstrap_with=rows) as solver:
        solver.conf_budget(budget);ans=solver.solve_limited();print(i,ans,round(perf_counter()-t,3),solver.accum_stats())
        if ans:
            m=set(solver.get_model());print([''.join(str(x)+',' for x in range(16) if c[x][k] in m) for k in range(3)],sum(x in m for x in f.values()))
