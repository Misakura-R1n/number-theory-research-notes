"""Mix admissible residue classes across independent covers, separating missed integers exactly."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from math import gcd,lcm
from pathlib import Path
from random import Random
import json
import sys
from sympy import factorint,isprime

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'class-exchange'))
from thin import CardEnc,EncType,IDPool,Solver


def read_rows(path):
    rows=[tuple(map(int,s.split())) for s in path.read_text().splitlines() if s.strip()]
    assert all(m>=2 and 0<=r<m and isprime(2*m+1) for m,r in rows),path.name
    return rows


def options(shift,small):
    files=list(ROOT.glob('checked-*.txt'))+[ROOT/'witness-half-no2.txt',ROOT/'even-closed-1152.txt']
    files+=list((ROOT/'class-exchange').rglob('*half.txt'))
    rows={row for p in files for row in read_rows(p)}
    for p in (ROOT/'small-conflicts').glob('*-full-*.json'):
        v=json.loads(p.read_text())
        assert v['remaining']==0
        rows.update(tuple(map(int,t.split())) for t in (p.parent/v['seed']).read_text().splitlines()[1:])
        for z in v['stages']:rows.update(map(tuple,z['classes']))
    palette={(m,(a+h)%m) for m,a in rows for h in range(shift+1)}
    palette.update((m,a) for m in range(2,small+1) if isprime(2*m+1) for a in range(m))
    return sorted(palette)


@cache
def factor(m):return tuple(factorint(m).items())


class Oracle:
    def __init__(self,rows):
        self.rows=rows
        self.L=lcm(*(m for m,a in rows))
        self.s=Solver(name='cadical195');ids=IDPool()
        self.digits={};self.crt=[]
        for p,e in factor(self.L):
            pe=p**e;co=self.L//pe;self.crt.append((p,e,co*pow(co,-1,pe)))
            for j in range(e):
                ds=[ids.id() for _ in range(p)];self.digits[p,j]=ds
                self.s.append_formula(CardEnc.equals(ds,1,vpool=ids,encoding=EncType.seqcounter).clauses)
        self.gates=[]
        for m,a in rows:
            g=ids.id();self.gates.append(g)
            self.s.add_clause([-g]+[-self.digits[p,j][a//p**j%p] for p,e in factor(m) for j in range(e)])
    def hole(self,taken):
        if not self.s.solve(assumptions=[self.gates[i] for i in taken]):return None
        model=set(self.s.get_model());z=0
        for p,e,co in self.crt:
            r=sum(next(i for i,v in enumerate(self.digits[p,j]) if v in model)*p**j for j in range(e))
            z+=co*r
        z%=self.L
        assert all(z%self.rows[i][0]!=self.rows[i][1] for i in taken)
        return z
    def close(self):
        self.s.delete()


def run(tag,threshold,overlap,shift,rounds,ns,seed,fix,small,private):
    rng=Random(seed)
    rows=options(shift,small)
    by=defaultdict(dict)
    for i,(m,a) in enumerate(rows):by[m][a]=i
    dest=ROOT/'small-conflicts'/f'portfolio-{tag}.json'
    cachepath=dest.with_suffix('.holes')
    oracle=Oracle(rows)
    ids=IDPool();x=[[ids.id() for _ in rows] for _ in range(2)]
    preference=[set(read_rows(ROOT/'checked-walk-no3-5-15120.txt')),set(read_rows(ROOT/'class-exchange/thin-001.txt'))]
    with Solver(name='cadical195') as s:
        gates=[]
        def atmost(v):s.append_formula(CardEnc.atmost(v,1,vpool=ids,encoding=EncType.seqcounter).clauses)
        for m,r in by.items():
            vs=[[x[b][i] for i in r.values()] for b in range(2)]
            if overlap==0 or m<=threshold:
                atmost(vs[0]+vs[1])
            else:
                for w in vs:atmost(w)
                if overlap>=0:
                    a,b,g=ids.id(),ids.id(),ids.id()
                    for v in vs[0]:s.add_clause([-v,a])
                    for v in vs[1]:s.add_clause([-v,b])
                    s.add_clause([-a,-b,g]);gates.append(g)
        if gates and 0<=overlap<len(gates):
            s.append_formula(CardEnc.atmost(gates,overlap,vpool=ids,encoding=EncType.seqcounter).clauses)
        if fix:
            s.add_clause([x[0][by[2][0]]]);s.add_clause([x[1][by[3][0]]])
        phases=[x[b][i] if row in preference[b] else -x[b][i] for b in range(2) for i,row in enumerate(rows)]
        s.set_phases(phases)
        def support(z):return [rr[a] for m,rr in by.items() if (a:=z%m) in rr]
        cuts=set()
        def cover(z):
            z%=oracle.L
            idx=support(z)
            if z not in cuts:
                cuts.add(z)
                for b in range(2):s.add_clause([x[b][i] for i in idx])
            return idx
        for z in range(180):cover(z)
        for _ in range(ns):cover(rng.randrange(oracle.L))
        if cachepath.exists():
            for z in cachepath.read_text().splitlines():cover(int(z))
        if private:
            idx={r:i for i,r in enumerate(rows)}
            for P in preference:
                source={idx[r] for r in P}
                assert oracle.hole(source) is None
                for i in sorted(source):
                    missed=oracle.hole(source-{i})
                    if missed is not None:cover(missed)
        print('candidates',len(rows),'moduli',len(by),'period',oracle.L,'initial cuts',len(cuts),flush=True)
        status='round_limit'
        with cachepath.open('a') as log:
            for it in range(rounds):
                s.conf_budget(250000)
                ok=s.solve_limited()
                if ok is not True:
                    status='portfolio_unsat' if ok is False else 'conflict_limit'
                    break
                model=set(s.get_model())
                selected=[[i for i,v in enumerate(x[b]) if v in model] for b in range(2)]
                found=False
                for chosen in selected:
                    probe=set(chosen)
                    for _ in range(16):
                        z=oracle.hole(probe)
                        if z is None:break
                        # At least one new class must meet this residue.
                        assert support(z) and not set(chosen).intersection(support(z))
                        idx=cover(z);log.write(str(z)+'\n')
                        probe.update(idx);found=True
                log.flush()
                if not found:
                    print('verified on all integers, thinning',flush=True)
                    sets=[set(v) for v in selected]
                    repeats={rows[i][0] for i in sets[0]}&{rows[i][0] for i in sets[1]}
                    for chosen in sets:
                        for i in sorted(chosen,key=lambda i:(rows[i][0] not in repeats,rows[i][0])):
                            if oracle.hole(chosen-{i}) is None:chosen.remove(i)
                    sides=[sorted(rows[i] for i in chosen) for chosen in sets]
                    repeated=sorted(set(dict(sides[0]))&set(dict(sides[1])))
                    assert all(len(dict(ss))==len(ss) for ss in sides)
                    assert overlap<0 or len(repeated)<=overlap
                    assert not repeated or min(repeated)>threshold
                    dest.write_text(json.dumps(dict(answer='complete' if not repeated else 'two_halves',
                                                    repeated=repeated,sides=sides,rounds=it+1),indent=2))
                    print('verified',len(sides[0]),len(sides[1]),'shared',repeated,flush=True)
                    oracle.close();return
                if it%20==0:print(it,'cuts',len(cuts),'selected',list(map(len,selected)),flush=True)
        dest.write_text(json.dumps(dict(answer=status,cuts=len(cuts),rows=len(rows),threshold=threshold,
                                        overlap=overlap,shift=shift)))
        print(status,len(cuts),flush=True)
    oracle.close()


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('tag');p.add_argument('--threshold',type=int,default=6)
    p.add_argument('--overlap',type=int,default=-1);p.add_argument('--shift',type=int,default=0)
    p.add_argument('--rounds',type=int,default=250);p.add_argument('--points',type=int,default=1200)
    p.add_argument('--rng',type=int,default=273179);p.add_argument('--fix',action='store_true')
    p.add_argument('--small',type=int,default=0);p.add_argument('--private-points',action='store_true')
    a=p.parse_args();run(a.tag,a.threshold,a.overlap,a.shift,a.rounds,a.points,a.rng,a.fix,a.small,a.private_points)
