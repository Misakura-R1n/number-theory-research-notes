"""Replace several indispensable classes by one using exact congruences of their private points."""
from argparse import ArgumentParser
from collections import defaultdict
from math import gcd
from pathlib import Path
from sympy import divisors, isprime
from portfolio273 import Oracle, factor, read_rows


class Checker(Oracle):
    def matches(self,m,a):
        return [self.digits[p,j][a//(p**j)%p] for p,e in factor(m) for j in range(e)]

    def complement(self,m,a):
        key=(m,a)
        if key not in self.negative:
            g=self.s.nof_vars()+1
            self.s.add_clause([-g]+[-v for v in self.matches(m,a)])
            self.negative[key]=g
        return self.negative[key]

    def witness(self,conditions):
        if not self.s.solve(assumptions=conditions):
            return None
        values=set(self.s.get_model())
        return sum(co*sum(next(i for i,v in enumerate(self.digits[p,j]) if v in values)*p**j
                          for j in range(e)) for p,e,co in self.crt)%self.L

    def private_coset(self,i):
        m,a=self.rows[i]
        context=self.gates[:i]+self.gates[i+1:]+self.matches(m,a)
        x=self.witness(context)
        if x is None:
            return None
        d=self.L
        for p,e in factor(self.L):
            q=p**e
            while q>1:
                q=gcd(q,d)
                if q==1:break
                y=self.witness(context+[self.complement(q,x%q)])
                if y is None:break
                d=gcd(d,x-y)
        assert d%m==0 and x%m==a
        return x,d


def shorten(path,output,avoid,other,rounds,single=False):
    rows=read_rows(path)
    for generation in range(rounds):
        O=Checker(rows);O.negative={}
        assert O.hole(range(len(rows))) is None
        taken={m for m,a in rows}
        bank=defaultdict(list); redundant=[]
        for i,(m,a) in enumerate(rows):
            result=O.private_coset(i)
            if result is None:
                redundant.append(i)
                continue
            x,d=result
            for t in divisors(d):
                if t>=2 and t not in taken|avoid|other and isprime(2*t+1):
                    bank[t,x%t].append(i)
        active=set(range(len(rows)))
        gates=set(O.gates)
        def remove(i):
            gate=O.gates[i]
            if O.witness(list(gates-{gate})+O.matches(*rows[i])) is not None:
                return False
            gates.remove(gate);active.remove(i);return True
        redundant.sort(key=lambda i:rows[i][0] not in other)
        for i in redundant:remove(i)
        added=[]
        def rank(candidates):
            return sorted(candidates,key=lambda v:(-sum(rows[i][0] in other for i in v[1]),
                                                   -len(v[1]),v[0][0],v[0][1]))
        for (t,z),targets in rank(bank.items()):
            targets=[i for i in targets if i in active]
            if t in {m for m,a in added} or not targets:
                continue
            def improves_one(i):
                return rows[i][0] in other or (single and t<rows[i][0])
            if len(targets)<2 and not any(improves_one(i) for i in targets):
                continue
            old_gates=gates.copy();old_active=active.copy()
            gates.add(O.complement(t,z))
            removed=[i for i in sorted(targets,key=lambda i:rows[i][0] not in other) if remove(i)]
            if len(removed)>=2 or any(improves_one(i) for i in removed):
                added.append((t,z))
            else:
                gates=old_gates;active=old_active
        assert O.witness(list(gates)) is None
        new=sorted([rows[i] for i in active]+added)
        O.close()
        print(generation,len(rows),'to',len(new),'shared',len(dict(new).keys()&other),
              'replacements',len(added),flush=True)
        assert len(dict(new))==len(new)
        output.write_text(''.join(f'{m} {a}\n' for m,a in new))
        if set(new)==set(rows):return
        rows=new


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('source',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--other',type=Path);p.add_argument('--ban',nargs='*',type=int,default=[])
    p.add_argument('--rounds',type=int,default=4)
    p.add_argument('--single',action='store_true')
    args=p.parse_args()
    other=set(dict(read_rows(args.other))) if args.other else set()
    shorten(args.source,args.output,set(args.ban),other,args.rounds,args.single)
