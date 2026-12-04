"""Private two-vertex extension search on new 405-edge cores, without a preassigned common link."""
from itertools import combinations
from pathlib import Path
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195
from time import monotonic
import argparse,json
P=list(combinations(range(17),2));T=list(combinations(range(17),3))
root=Path(__file__).resolve().parent
def instance(h,goal):
    pool=IDPool();cs=[]
    links=[{p:pool.id((layer,p)) for p in P} for layer in range(2)]
    R=[pool.id(('R',i)) for i in range(17)]
    deg=[0]*17
    def at_least(variables,n):
        variables=list(variables)
        if n>0:cs.extend(CardEnc.atleast(variables,n,vpool=pool,encoding=EncType.kmtotalizer).clauses)
    def at_most(variables,n):
        variables=list(variables)
        if n<len(variables):cs.extend(CardEnc.atmost(variables,n,vpool=pool,encoding=EncType.kmtotalizer).clauses)
    for idx,t in enumerate(T):
        if h>>idx&1:
            for i in t:deg[i]+=1
            for layer in links:cs.append([-layer[p] for p in combinations(t,2)])
    for i,j in P:cs.append([-R[i],-R[j],-links[0][i,j],-links[1][i,j]])
    cap18=485 if goal==574 else 486
    mindegree=goal-cap18
    for layer in links:
        at_most(layer.values(),cap18-405)
        at_least([*R,*layer.values()],mindegree)
    at_least(R,2*mindegree-(goal-405))
    at_least([*R,*links[0].values(),*links[1].values()],goal-405)
    for i in range(17):at_least([R[i]]+[l[p] for p in P if i in p for l in links],mindegree-deg[i])
    return cs,links,R
def check(h,goal,layers,R,model):
    chosen=set(model)
    edges={t for j,t in enumerate(T) if h>>j&1}
    for layer,l in enumerate(layers):
        edges.update((*p,17+layer) for p,v in l.items() if v in chosen)
    edges.update((v,17,18) for v,r in enumerate(R) if r in chosen)
    assert len(edges)>=goal and all(any(t not in edges for t in combinations(q,3)) for q in combinations(range(19),4))
    return sorted(edges)
def main():
    p=argparse.ArgumentParser();p.add_argument('goal',type=int);p.add_argument('budget',type=int);p.add_argument('--limit',type=int,default=100000);a=p.parse_args()
    hs=[]
    for file in ['ferrers-17-new.txt','new405-trades/initial-nonferrers-new.txt']:hs.extend(int(s,16) for s in (root/file).read_text().splitlines())
    hs=sorted(set(hs));assert len(hs)==79
    folder=root/f'new405-two-link-{a.goal}-{a.budget}';folder.mkdir(exist_ok=True)
    for i,h in enumerate(hs[:a.limit]):
        dest=folder/f'{i:03d}.json'
        if dest.exists():continue
        cs,links,R=instance(h,a.goal);start=monotonic()
        with Cadical195(bootstrap_with=cs) as sat:
            sat.conf_budget(a.budget);out=sat.solve_limited()
            r=dict(i=i,source=hex(h),result=out,conflicts=sat.accum_stats()['conflicts'],seconds=round(monotonic()-start,3))
            if out:r['edges']=check(h,a.goal,links,R,sat.get_model())
        dest.write_text(json.dumps(r))
        print(i,out,r['seconds'],flush=True)
        if out and a.goal==574:break
if __name__=='__main__':main()

