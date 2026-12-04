"""Find finite tetrahedron-free covered subgraphs outside the C4-free FDF envelope."""
from pathlib import Path
from itertools import combinations,permutations
import sys,os,random,json,argparse
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos963-sat-runtime'))
from pysat.solvers import Solver
from pysat.formula import IDPool

ROOT=Path(__file__).resolve().parent
def embeddable(n,E,proof=False,general=False):
    vs=IDPool();ar={(i,j):vs.id() for i in range(n) for j in range(n) if i!=j};ne={a:vs.id() for a in combinations(range(n),2)};clauses=[]
    def eq(i,j):return ne[tuple(sorted((i,j)))]
    for (i,j),absent in ne.items():
        f,r=ar[i,j],ar[j,i];clauses.extend(([f,r,absent],[-f,-r],[-f,-absent],[-r,-absent]))
    for triple in combinations(range(n),3):
        i,j,k=triple
        for u,v,w in [(i,j,k),(j,k,i),(k,i,j)]:
            if not general:clauses.append([-eq(u,v),-eq(v,w),eq(u,w)])
            if triple in E:
                clauses.append([-ar[u,v],-ar[u,w]])
                if general:clauses.append([-eq(u,v),-eq(u,w)])
        if not general and triple in E:clauses.append([-eq(i,j),-eq(j,k)])
    for four in combinations(range(n),4):
        a=four[0]
        for b,c,d in permutations(four[1:]):clauses.append([-eq(a,c),-eq(b,d),-ar[a,b],-ar[b,c],-ar[c,d],-ar[d,a]])
    with Solver(name='cadical195',bootstrap_with=clauses,with_proof=proof) as s:
        possible=s.solve();pr=s.get_proof() if proof and not possible else None
    return possible,clauses,vs.top,pr

def make(k,mult,rng):
    assert k%2==0
    arcs=set()
    for i,j in combinations(range(k),2):
        if i//2!=j//2:arcs.add((i,j) if rng.randrange(2) else (j,i))
    R={t for t in combinations(range(k),3) if all(sum((i,j) in arcs for j in t)<=1 for i in t)}
    cuts=[]
    for q in combinations(range(k),4):
        fs=list(combinations(q,3))
        if all(t in R for t in fs):
            t=rng.choice(fs);R.remove(t);cuts.append(t)
    E=set()
    for t in combinations(range(k*mult),3):
        a,b,c=[x//mult for x in t]
        if (a,b,c) in R or (a==b and (a,c) in arcs) or (b==c and (b,a) in arcs):E.add(t)
    assert all(not all(t in E for t in combinations(q,3)) for q in combinations(range(k*mult),4))
    return arcs,R,cuts,E

def run(k,mult,limit,general=False):
    rng=random.Random(500);n=k*mult
    for i in range(limit):
        arcs,R,cuts,E=make(k,mult,rng)
        if not cuts:continue
        ok,_,_,_=embeddable(n,E,general=general)
        if ok:continue
        p,clauses,nn,proof=embeddable(n,E,True,general);assert not p
        mode='general-' if general else ''
        tag=ROOT/f'clone-nonfdf-{mode}{n}';tag.with_suffix('.json').write_text(json.dumps(dict(n=n,types=k,multiplicity=mult,arcs=sorted(arcs),transversals=sorted(R),omitted_cycle_faces=cuts,edges=sorted(E),trial=i)),encoding='ascii')
        tag.with_suffix('.cnf').write_text(f'p cnf {nn} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses),encoding='ascii')
        tag.with_suffix('.drat').write_text('\n'.join(proof)+'\n',encoding='ascii');print('WITNESS',n,len(E),i,len(clauses),len(proof));return
    print('none',n,limit)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('k',type=int);p.add_argument('multiplicity',type=int);p.add_argument('--limit',type=int,default=500);p.add_argument('--general',action='store_true');a=p.parse_args();run(a.k,a.multiplicity,a.limit,a.general)
