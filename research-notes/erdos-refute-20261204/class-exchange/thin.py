"""Incremental CRT-digit SAT deletion test on the supplied half-covers."""
from pathlib import Path
import sys,os,json,argparse,random
from math import lcm
from sympy import factorint
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType

def thin(filename,tag,seed):
    classes=[tuple(map(int,row.split())) for row in (ROOT/filename).read_text().splitlines()]
    ac={i for i in range(len(classes))};L=lcm(*(m for m,a in classes));pool=IDPool();deleted=[]
    order=list(ac);random.Random(seed).shuffle(order)
    # Priority to remove moduli used in the other parity, when they are redundant.
    conflicts={int(s.split()[0]) for s in (ROOT/'checked-half-no3-5040.txt').read_text().splitlines()}
    order.sort(key=lambda i:classes[i][0] not in conflicts)
    use=[pool.id(('active',i)) for i in range(len(classes))]
    digits={}
    with Solver(name='cadical195') as sat:
        for q,e in factorint(L).items():
            for j in range(e):
                vs=[pool.id((q,j,v)) for v in range(q)]
                sat.append_formula(CardEnc.equals(vs,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        for i,(m,a) in enumerate(classes):
            match=[pool.id((q,j,a//q**j%q)) for q,e in factorint(m).items() for j in range(e)]
            digits[i]=match
            sat.add_clause([-use[i]]+[-x for x in match])
        def active(skip=None):return [use[i] if i in ac and i!=skip else -use[i] for i in range(len(classes))]
        assert not sat.solve(assumptions=active())
        for it,i in enumerate(order):
            if not sat.solve(assumptions=active(i)+digits[i]):
                ac.remove(i);deleted.append(classes[i][0])
        assert not sat.solve(assumptions=active())
    rows=sorted(classes[i] for i in ac)
    (HERE/f'{tag}.txt').write_text(''.join(f'{m} {a}\n' for m,a in rows),encoding='ascii')
    print(len(classes),len(rows),len(set(m for m,a in rows)&conflicts),sum(1/m for m,a in rows),flush=True)
    return rows
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('file');a.add_argument('tag');a.add_argument('seed',type=int)
    v=a.parse_args();thin(v.file,v.tag,v.seed)
