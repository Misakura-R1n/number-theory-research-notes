"""Bound both target primes for independent low-axis substitutions."""
from argparse import ArgumentParser
from collections import Counter
from math import lcm
from pathlib import Path
import json
from sympy import divisors,primerange,isprime
from coordinate_synth273 import read_rows,describe,synth


def run(args):
    fixed=set(dict(read_rows(Path(args.fixed))))
    names=['coord-seed-34-1.txt','checked-half-no3-10080.txt','private-no2-nine.txt']
    out=[]
    for name in names:
        src=read_rows(Path(name));rows,ps=describe(src)
        tail=lcm(*(m for m,a in src))//(2**ps[2]*3**ps[3])
        base={(p,j):(p,j,{}) for p,e in ps.items() for j in range(e)}
        for large, small in [(2,3),(3,2)]:
            for r in [2,3]:
                sh=base.copy()
                B=tail*r**ps[small];ds=divisors(B);e=ps[large];opts=set()
                for j in range(ps[small]):sh[small,j]=(r,j,{})
                for j in range(ps[large]):sh[large,j]=(0,0,{})
                status,ans,_=synth(rows,sh,set(),fixed,args.budget,args.iter,args.conflicts,args.solver,{2,3})
                if ans:
                    Path(f'coord-all-constant-{name[:-4]}-{small}-{r}.txt').write_text(''.join(f'{m} {a}\n' for m,a in ans))
                reduced=status
                for q in set(primerange(2,len(ds)+2))|set(ps)|{r}:
                    if B%q==0:
                        opts.add(q);continue
                    denom=q**e;numer=0;shared=[]
                    for j in range(1,e+1):
                        for d in ds:
                            m=d*q**j
                            if isprime(2*m+1):
                                if m in fixed:shared.append(denom//q**j)
                                else:numer+=denom//q**j
                    if numer+sum(sorted(shared,reverse=True)[:args.budget])>=denom:opts.add(q)
                detail=[];count=Counter()
                for q in sorted(opts):
                    for j in range(ps[large]):sh[large,j]=(q,j,{})
                    status,ans,stats=synth(rows,sh,set(),fixed,args.budget,args.iter,args.conflicts,args.solver,{2,3})
                    count[status]+=1;detail.append([q,status,dict(stats)])
                    if ans:
                        p=Path(f'coord-double-all-success-{name[:-4]}-{large}-{q}-{r}.txt')
                        p.write_text(''.join(f'{m} {a}\n' for m,a in ans))
                        print('certificate',p,len(ans),flush=True)
                out.append(dict(source=name,large=large,small=small,r=r,tail=B,fixed=args.fixed,budget=args.budget,
                                divisors=len(ds),constant=reduced,results=detail))
                tag='' if args.fixed=='coord-seed-34-0.txt' and args.budget==2 else '-'+Path(args.fixed).stem+'-'+str(args.budget)
                dest=Path(f'coord-double-all-{args.solver}{tag}.json')
                dest.write_text(json.dumps(out,indent=2))
                print(name,large,r,reduced,len(opts),max(opts),count,flush=True)


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--solver',default='cadical195')
    p.add_argument('--fixed',default='coord-seed-34-0.txt');p.add_argument('--budget',type=int,default=2)
    p.add_argument('--iter',type=int,default=450);p.add_argument('--conflicts',type=int,default=15000)
    run(p.parse_args())
