"""Feasibility of outside link graphs for a fixed 14-core and small total codegree deficit."""
from itertools import combinations
from pathlib import Path
from collections import Counter
from time import perf_counter
import os, sys, argparse
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos963-sat-runtime'))
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Cadical195

def formula(mask,n,k,full,need_edges=True):
    old=range(14);points=range(n);triples=list(combinations(old,3))
    base={t for b,t in enumerate(triples) if mask>>b&1}
    limit=n-9
    pool=IDPool(); rows=[]; incidence={}
    selected=[]
    for t in combinations(points,3):
        if t[2]<14:continue
        v=pool.id(t);selected.append(v)
        for p in combinations(t,2):incidence.setdefault(p,[]).append(v)
    for q in combinations(points,4):
        if q[-1]<14:continue
        if not full and q[-2]>=14:continue
        g=[t for t in combinations(q,3)]
        if any(t[2]<14 and t not in base for t in g):continue
        rows.append([-pool.id(t) for t in g if t[2]>=14])
    slack=[]
    for p,occ in incidence.items():
        if not full and p[-1]>=14:continue
        present=sum(p[0] in t and p[1] in t for t in base)
        necessary=limit-present
        if necessary<=0:continue
        allowed=[pool.id(('w',p,i)) for i in range(min(k,necessary))]
        slack.extend(allowed)
        rows+=CardEnc.atleast(occ+allowed,necessary,vpool=pool,encoding=EncType.seqcounter).clauses
    rows+=CardEnc.atmost(slack,k,vpool=pool,encoding=EncType.seqcounter).clauses
    if full and need_edges:
        target={17:405,18:486}[n]-len(base)
        rows+=CardEnc.atleast(selected,target,vpool=pool,encoding=EncType.totalizer).clauses
    return rows

def check(mask,n,k,full,need_edges=True):
    with Cadical195(bootstrap_with=formula(mask,n,k,full,need_edges)) as sat:
        return sat.solve()
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int);p.add_argument('k',type=int)
    p.add_argument('--full',action='store_true');p.add_argument('--limit',type=int)
    args=p.parse_args();table=Path('severity-17-upto3.txt' if args.n==17 else 'severity-18-upto4.txt')
    counts=Counter();start=perf_counter()
    with Path('outside-%d-%d-%s.txt'%(args.n,args.k,'full' if args.full else 'partial')).open('w') as out:
        for row in table.read_text().splitlines():
            cost,data=row.split()
            if int(cost)>args.k:continue
            if args.limit and sum(counts.values())>=args.limit:break
            if args.full and not check(int(data,16),args.n,args.k,False):counts[False]+=1;continue
            sat=check(int(data,16),args.n,args.k,args.full)
            counts[sat]+=1
            if sat:out.write(data+'\n');out.flush()
    print(counts,'seconds',perf_counter()-start)
