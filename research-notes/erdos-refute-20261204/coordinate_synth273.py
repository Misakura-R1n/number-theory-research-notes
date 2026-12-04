"""Synthesize CRT digit embeddings and admissible source labels in one SAT model."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
from pathlib import Path
from random import Random
import json

from coordinate_image273 import choices, describe, maps
from portfolio273 import read_rows, CardEnc, EncType, IDPool, Solver


def synth(rows, shape, ban, soft, budget, limit, conflicts, solver_name='cadical195',arbitrary=frozenset()):
    ids=IDPool(); domains={}; by=defaultdict(list); used={}; stats=Counter()
    for (p,i),(q,j,_) in shape.items():
        by[q,j].append((p,i))
    sol=Solver(name=solver_name)
    def atmost(lits,k):
        if len(lits)>k:
            sol.append_formula(CardEnc.atmost(lits,k,vpool=ids,encoding=EncType.seqcounter).clauses)
    for (q,j),group in by.items():
        pivot=min(group,key=lambda v:(v[0] in arbitrary,v[0]!=q,v))
        for p,i in sorted(group):
            table=[]
            for t in range(max(1,q)):
                line=[ids.id(('map',p,i,t,v)) for v in range(p)]
                sol.add_clause(line);atmost(line,1);table.append(line)
            domains[p,i]=table
            if q:
                for v in range(p):
                    if p in arbitrary:continue
                    if q<=p:atmost([line[v] for line in table],1)
                    else:sol.add_clause([line[v] for line in table])
                # Change the names of the target digit once for every shared group.
                if (p,i)==pivot:
                    if q==p and p not in arbitrary:
                        for t,line in enumerate(table):sol.add_clause([line[t]])
                    else:
                        for t in range(q-1):
                            for v in range(p):
                                sol.add_clause([-table[t][v]]+table[t+1][v+int(q<=p and p not in arbitrary):])
    available=defaultdict(dict)
    def label(d,r):
        gate=available[d].get(r)
        if gate:return gate
        gate=ids.id(('class',d,r))
        for old in available[d].values():sol.add_clause([-gate,-old])
        available[d][r]=gate
        if d in used:sol.add_clause([-gate,used[d]])
        return gate
    for m in soft:used[m]=ids.id(('cap',m))
    atmost(list(used.values()),budget)
    compiled=[]
    for row in rows:
        d=1
        for p,i,v in row:
            q,j,_=shape[p,i]
            if q:d=lcm(d,q**(j+1))
        options=[m for m in choices(d) if m not in ban and (budget or m not in soft)]
        compiled.append((row,d,options))
    allopts=set(m for _,_,opts in compiled for m in opts)
    mass=sum((Fraction(1,d) for d in allopts-soft),Fraction())+sum(
        sorted((Fraction(1,d) for d in allopts&soft),reverse=True)[:budget],Fraction())
    if mass<1:
        sol.delete();return 'capacity',None,stats
    def enforce(row,opts,x):
        lits=[]
        for p,i,v in row:
            q,j,_=shape[p,i];t=x//(q**j)%q if q else 0
            lits.append(-domains[p,i][t][v])
        sol.add_clause(lits+[label(m,x%m) for m in opts])
        stats['clauses']+=1
    for row,d,opts in compiled:
        if d<=12 or (not opts and d<=300):
            for x in range(d):enforce(row,opts,x)
    for it in range(limit):
        sol.conf_budget(conflicts)
        status=sol.solve_limited()
        if status is not True:
            sol.delete();return ('conflict_budget' if status is None else 'unsat'),None,stats
        model=set(sol.get_model()); selected={m:r for m,rr in available.items() for r,v in rr.items() if v in model}
        mp={}
        for (p,i),tab in domains.items():
            q,j,_=shape[p,i];inv=defaultdict(set)
            for t,line in enumerate(tab):
                inv[next(v for v,gate in enumerate(line) if gate in model)].add(t)
            mp[p,i]=(q,j,inv)
        errors=0
        for row,d,opts in compiled:
            axes={}
            for p,i,v in row:
                q,j,inv=mp[p,i]
                if not inv[v]:
                    break
                if q:
                    axes[q,j]=axes.get((q,j),inv[v])&inv[v]
                    if not axes[q,j]:break
            else:
                order=sorted(axes)
                primepowers={q:max(q**(j+1) for qq,j in order if qq==q) for q,j in order}
                coeffs=[q**j*(d//primepowers[q])*pow(d//primepowers[q],-1,primepowers[q]) for q,j in order]
                targets=[]
                for m in opts:
                    if m not in selected:continue
                    r=selected[m]
                    targets.append({u:(r//(q**j))%q for u,(q,j) in enumerate(order) if m%(q**(j+1))==0})
                def missing(k,terms,acc):
                    if any(not term for term in terms):return None
                    if k==len(order):return acc%d
                    if not terms:
                        return (acc+sum(next(iter(axes[order[i]]))*coeffs[i] for i in range(k,len(order))))%d
                    for value in axes[order[k]]:
                        next_terms=[{j:v for j,v in term.items() if j!=k} for term in terms
                                    if term.get(k,value)==value]
                        hole=missing(k+1,next_terms,acc+value*coeffs[k])
                        if hole is not None:return hole
                    return None
                x=missing(0,targets,0)
                if x is not None:enforce(row,opts,x);errors+=1
        stats['iterations']+=1
        if not errors:
            sol.delete();return 'success',sorted(selected.items()),stats
    sol.delete();return 'iteration_budget',None,stats


def run(args):
    rng=Random(args.seed); ban=set(args.ban)
    soft=set(dict(read_rows(args.other))) if args.other else set()
    files=[Path(p) for p in args.inputs]; data=[describe(read_rows(p)) for p in files]
    seen=set();count=Counter();tally=Counter();best=None
    for n in range(args.trials):
        i=rng.randrange(len(files)); rows,powers=data[i]
        shape,_=maps(powers,rng)
        if args.inflate:
            # Replace one original radix by a larger prime; old classes now
            # pull back to unions of several progressions, checked one by one.
            p=rng.choice([p for p in powers if p<=13])
            q=rng.choice([q for q in [3,5,7,11,13,17,19] if p<q<=max(7,2*p+1)])
            if rng.random()<.6:
                shape={(u,j):(u,j,{}) for u,e in powers.items() for j in range(e)}
            for j in range(powers[p]):
                shape[p,j]=(q,j,{})
        ident=(i,tuple((p,j,q,k) for (p,j),(q,k,_) in shape.items()))
        if ident in seen:continue
        seen.add(ident)
        status,ans,stats=synth(rows,shape,ban,soft,args.budget,args.iterations,args.conflicts)
        count[status]+=1;tally.update(stats)
        if ans:
            rank=(len(soft&dict(ans).keys()),len(ans))
            if best is None or rank<best:
                best=rank
                args.out.with_suffix('.txt').write_text(''.join(f'{m} {r}\n' for m,r in ans))
                print('witness',n,rank,flush=True)
        if (n+1)%100==0:print(n+1,count,flush=True)
    report=dict(inputs=args.inputs,seed=args.seed,ban=args.ban,other=str(args.other),budget=args.budget,
                iterations=args.iterations,conflicts=args.conflicts,trials=args.trials,status=count,
                total=tally,best=best,inflate=args.inflate)
    print(report,flush=True);args.out.with_suffix('.json').write_text(json.dumps(report,indent=2))


if __name__=='__main__':
    a=ArgumentParser();a.add_argument('out',type=Path);a.add_argument('inputs',nargs='+')
    a.add_argument('--ban',type=int,nargs='*',default=[]);a.add_argument('--other',type=Path)
    a.add_argument('--budget',type=int,default=0);a.add_argument('--trials',type=int,default=300)
    a.add_argument('--iterations',type=int,default=100);a.add_argument('--conflicts',type=int,default=10000)
    a.add_argument('--seed',type=int,default=273462)
    a.add_argument('--inflate',action='store_true')
    run(a.parse_args())
