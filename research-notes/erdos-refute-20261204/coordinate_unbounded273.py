"""Reduce all fresh prime replacements to finite exceptional prime lists."""
from collections import Counter
from math import lcm
from pathlib import Path
from argparse import ArgumentParser
import json
from sympy import divisors,isprime,primerange
from coordinate_synth273 import describe,read_rows,synth


def classify(args):
    fixed=set(dict(read_rows(Path('coord-seed-34-0.txt'))))
    names=['coord-seed-34-1.txt','checked-half-no3-10080.txt','private-no2-nine.txt']
    records=[]
    for name in names:
        src=read_rows(Path(name));rows,ps=describe(src)
        L=lcm(*(m for m,r in src))
        ident={(p,i):(p,i,{}) for p,e in ps.items() for i in range(e)}
        for p,e in ps.items():
            b=L//(p**e);ds=divisors(b);rec=[];sh=ident.copy()
            for i in range(e):sh[p,i]=(0,0,{})
            status,answer,_=synth(rows,sh,set(),fixed,2,600,50000,args.solver)
            if answer:
                Path(f'coord-constant-{name[:-4]}-{p}.txt').write_text(''.join(f'{m} {r}\n' for m,r in answer))
            # All larger fresh primes have total q-directional capacity <1.
            for q in primerange(2,len(ds)+2):
                if b%q==0 or q==p:continue
                # For these labels take the q-directional weight, not 1/m.
                numer=0;denom=q**e;shared=[]
                for j in range(1,e+1):
                    for d in ds:
                        t=d*q**j
                        if isprime(2*t+1):
                            if t in fixed:shared.append(denom//q**j)
                            else:numer+=denom//q**j
                numer+=sum(sorted(shared,reverse=True)[:2])
                if numer>=denom:rec.append(q)
            record=dict(source=name,p=p,exponent=e,remaining_period=b,divisors=len(ds),constant=status,fresh=rec)
            records.append(record)
            print(name,p,status,len(ds),'exceptional',len(rec),'largest',max(rec,default=0),flush=True)
    Path(f'coord-unbounded-{args.solver}.json').write_text(json.dumps(records,indent=2))


def certify(args):
    fixed=set(dict(read_rows(Path('coord-seed-34-0.txt'))))
    records=json.loads(Path(f'coord-unbounded-{args.solver}.json').read_text());out=[]
    for rec in records:
        name=rec['source'];p=rec['p'];e=rec['exponent']
        if args.short and name.startswith('private'):continue
        src=read_rows(Path(name));rows,ps=describe(src)
        ident={(u,i):(u,i,{}) for u,f in ps.items() for i in range(f)}
        candidates=sorted(set(rec['fresh'])|set(ps))
        count=Counter();details=[]
        for q in candidates:
            sh=ident.copy()
            for i in range(e):sh[p,i]=(q,i,{})
            status,answer,stats=synth(rows,sh,set(),fixed,2,550,30000,args.solver,
                                      {p} if args.arbitrary else set())
            if answer:
                Path(f'coord-unbounded-solution-{name[:-4]}-{p}-{q}.txt').write_text(''.join(f'{m} {r}\n' for m,r in answer))
            count[status]+=1;details.append([q,status,dict(stats)])
        out.append(dict(source=name,p=p,results=details))
        tag=('-short' if args.short else '')+('-arbitrary' if args.arbitrary else '')
        Path(f'coord-unbounded-replay-{args.solver}{tag}.json').write_text(json.dumps(out,indent=2))
        print(name,p,count,flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('mode',choices=['list','certify']);parser.add_argument('--solver',default='cadical195')
    parser.add_argument('--short',action='store_true')
    parser.add_argument('--arbitrary',action='store_true')
    a=parser.parse_args();(classify if a.mode=='list' else certify)(a)
