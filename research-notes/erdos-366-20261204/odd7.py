from pathlib import Path
from itertools import product
from math import gcd
from heegner import split,rfac,mul,pp
from search import value
import json,ast,re
D=Path(__file__).resolve().parent;limit=100;d=7;s=2
rows=[]; cmds=['print(version());','default(parisizemax,400000000);']
for odd in range(1,limit+1,2):
    ps=rfac(odd)
    if ps is None or any(not split(p,d,s) for p in ps):continue
    for e2,k2 in [(0,1),(1,2),(2,0)]:
        if (2 if e2 else 1)*odd>limit:continue
        for es in product((4,5),repeat=len(ps)):
            for tails in product((-1,1),repeat=max(0,len(ps)-(0 if k2 else 1))):
                signs=tails if k2 else ((1,*tails) if ps else ())
                g=pp((1,1),k2,d,s)
                for p,e,t in zip(ps,es,signs):
                    x,y=split(p,d,s);g=mul(g,pp((x,t*y),e,d,s),d,s)
                A,B=map(abs,g); c=[A,-3*d*B,-3*d*A,d*d*B];h=gcd(*c)
                if any(r['A']==A and r['B']==B for r in rows):continue
                mod=0
                for q in (2,3,4,7,8,9,13,16,19,27,31,37,43):
                    if not any(value(d,A,B,u,v)%q==8%q for u in range(q) for v in range(q) if q%2 or (u-v)%2==0):
                        mod=q;break
                i=len(rows);r=dict(i=i,odd=odd,e2=e2,k2=k2,A=A,B=B,mod=mod)
                if not mod and 8%h==0:
                    cs=[x//h for x in c];rhs=8//h
                    f=f'({cs[0]})*x^3+({cs[1]})*x^2+({cs[2]})*x+({cs[3]})'
                    r['rhs']=rhs; cmds.append(f'iferr(print("ROW {i} ",alarm(5,thue(thueinit({f},1),{rhs}))),E,print("ERR {i} ",E));')
                rows.append(r)
cmds += ['quit()']
(D/'odd7.gp').write_text('\n'.join(cmds)+'\n');(D/'odd7.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),sum('rhs'in r for r in rows))
