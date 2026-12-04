from itertools import product
from math import gcd,isqrt
from pathlib import Path
import sys,json
from search import value
ROOT=Path(__file__).resolve().parent
def rfac(R):
    ps=[];t=R
    for p in range(2,isqrt(R)+1):
        if t%p==0:
            t//=p
            if t%p==0:return None
            ps.append(p)
    if t>1:ps.append(t)
    return ps
def mul(a,b,d,s):
    v=a[0]*b[0]-d*a[1]*b[1];w=a[0]*b[1]+a[1]*b[0]
    assert v%s==0 and w%s==0
    return v//s,w//s
def pp(a,k,d,s):
    b=(s,0)
    for _ in range(k):b=mul(a,b,d,s)
    return b
def split(p,d,s):
    if p==2 or d%p==0:return None
    for b in range(1,isqrt(p*s*s//d)+1):
        a=isqrt(p*s*s-d*b*b)
        if a and a*a+d*b*b==p*s*s and (s==1 or a%2==b%2):return a,b
    return None
def obstruct(d,A,B,s):
    for q in (2,3,4,7,8,9,13,16,19,27,31,37,43):
        if not any(value(d,A,B,u,v)%q==s**4%q for u in range(q) for v in range(q) if not (s==2 and q%2==0 and (u-v)%2)):
            return q
    return 0

def generate(limit):
    rows=[];cmds=['print(version());','default(parisizemax,400000000);']; seen={}
    for d in (1,2,3,7,11,19,43,67,163):
        s=1 if d<3 else 2;units=[(s,0)] if d!=3 else [(2,0),(1,1),(1,-1)]
        for R in range(1,limit+1):
            ps=rfac(R)
            if ps is None or any(not split(p,d,s) for p in ps):continue
            for es in product((4,5),repeat=len(ps)):
                for ss0 in product((-1,1),repeat=max(0,len(ps)-1)):
                    signs=(1,*ss0) if ps else ()
                    for unit in units:
                        g=unit
                        for p,e,t in zip(ps,es,signs):
                            a,b=split(p,d,s)
                            g=mul(g,pp((a,t*b),e,d,s),d,s)
                        A,B=map(abs,g)
                        if (d,A,B) in seen:continue
                        i=len(rows);seen[d,A,B]=i;mod=obstruct(d,A,B,s)
                        c=[A,-3*d*B,-3*d*A,d*d*B]
                        h=gcd(*c)
                        row=dict(index=i,d=d,s=s,R=R,ps=ps,es=es,signs=signs,unit=unit,A=A,B=B,mod=mod,content=h)
                        if not mod and s**4%h==0:
                            cs=[v//h for v in c];rhs=s**4//h
                            f=f'({cs[0]})*x^3+({cs[1]})*x^2+({cs[2]})*x+({cs[3]})'
                            row.update(coeffs=cs,rhs=rhs)
                            cmds.append(f'iferr(print("ROW {i} ",alarm(5,thue(thueinit({f},1),{rhs}))),E,print("ERR {i} ",E));')
                        rows.append(row)
    cmds.append('quit()')
    (ROOT/f'heegner-{limit}.gp').write_text('\n'.join(cmds)+'\n')
    (ROOT/f'heegner-{limit}.json').write_text(json.dumps(rows,indent=2)+'\n')
    print('forms',len(rows),'require PARI',sum('coeffs' in r for r in rows))
if __name__=='__main__':generate(int(sys.argv[1]))
