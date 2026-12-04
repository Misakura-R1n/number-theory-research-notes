from itertools import product
from math import isqrt,prod
from pathlib import Path
import json
from search import power,mul,value
D=Path(__file__).resolve().parent
limit=100
def fac(z):
    out=[];t=z
    for p in range(2,isqrt(z)+1):
        if t%p==0:
            t//=p
            if t%p==0:return None
            out.append(p)
    if t>1:out.append(t)
    return out
def obs(A,B):
    for q in (2,4,8,16,3,9,27,7,13,19,31,37,43):
        if all(value(1,A,B,u,v)%q!=1 for u in range(q) for v in range(q)):return q
    return None
def split(p):
    return next((a,isqrt(p-a*a)) for a in range(1,isqrt(p)+1) if a*a+isqrt(p-a*a)**2==p)
rows=[]; cmds=['print(version());','default(parisizemax,256000000);']
for R in range(2,limit+1):
    ps=fac(R)
    if not ps or any(p%4!=1 for p in ps):continue
    for es in product([4,5],repeat=len(ps)):
        for signs in product([-1,1],repeat=len(ps)-1):
            gamma=(1,0)
            for p,e,s in zip(ps,es,(1,*signs)):
                a,b=split(p); gamma=mul(gamma,power((a,s*b),e,1),1)
            A,B=map(abs,gamma); index=len(rows);obstruction=obs(A,B)
            row=dict(i=index,R=R,primes=ps,exponents=es,signs=[1,*signs],A=A,B=B,local_obstruction=obstruction)
            if not obstruction:
                f=f'{A}*x^3-{3*B}*x^2-{3*A}*x+{B}'
                cmds.append(f'print("ROW {index} ",thue(thueinit({f},1),1));')
            rows.append(row)
cmds.append('quit()')
(D/'small-kernels.gp').write_text('\n'.join(cmds)+'\n')
(D/'small-kernels.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),sum(r['local_obstruction'] is None for r in rows),sorted(set(r['R'] for r in rows)))
