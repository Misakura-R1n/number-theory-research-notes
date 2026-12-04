from itertools import product
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys,ast
from heegner import rfac
from search import squarefree,value
OUT=Path(__file__).resolve().parent
MAXD=int(sys.argv[2]);LIM=int(sys.argv[3]);NAME=f'ideals-{MAXD}-{LIM}'
HEEG={1,2,3,7,11,19,43,67,163}
def blocks():
    ans=[];cmd=['print(version());']
    for d in range(2,MAXD+1):
        if d in HEEG or not squarefree(d):continue
        s=2 if d%4==3 else 1;disc=d if s==2 else 4*d
        Q=f'Qfb(1,{1 if s==2 else 0},{(d+1)//4 if s==2 else d})'
        for R0 in range(1,LIM+1,2):
            ps=rfac(R0)
            if ps is None or any(d%p==0 or pow(-d,(p-1)//2,p)!=1 for p in ps):continue
            for es in product((4,5),repeat=len(ps)):
                H=prod(p**e for p,e in zip(ps,es))
                ht=[(1,H,R0,0)]
                if d%8==7:
                    ht.append((2,2*H,R0,0))
                    if R0*2<=LIM:ht.extend([(2,4*H,2*R0,1),(2,H,2*R0,2)])
                for k,h,R,e2 in ht:
                    for C in range(1,isqrt(4*disc//9)+1):
                        ix=len(ans);N=C**3*h
                        ans.append(dict(idx=ix,d=d,s=s,k=k,H=h,R=R,e2=e2,C=C,N=N))
                        cmd.append(f'print("N {ix} ",qfbsolve({Q},{N},3));')
    (OUT/(NAME+'-norm.gp')).write_text('\n'.join(cmd+['quit()'])+'\n')
    (OUT/(NAME+'-blocks.json')).write_text(json.dumps(ans,indent=1)+'\n')
    print('norm queries',len(ans))
def parse(pre,tag):
    st={}
    for l in (OUT/(NAME+pre)).read_text().splitlines():
        assert not l.startswith('ERR'),l
        if l.startswith(tag+' '):
            _,ix,vs=l.split(' ',2);st[int(ix)]=ast.literal_eval(vs)
    return st
def setup():
    bl=json.loads((OUT/(NAME+'-blocks.json')).read_text());norms=parse('-norm.log','N')
    assert len(norms)==len(bl)
    forms=[];cmd=['print(version());','default(parisizemax,400000000);']
    for r in bl:
        d,s,k,C,N=r['d'],r['s'],r['k'],r['C'],r['N']
        groups=set((abs(s*a+(b if s==2 else 0)),abs(b)) for a,b in norms[r['idx']])
        # Direct enumeration of small norms checks both primitive and imprimitive qfbsolve outputs.
        if N<=50000:
            brute=set()
            for b in range(isqrt(N*s*s//d)+1):
                a=isqrt(N*s*s-d*b*b)
                if a*a+d*b*b==N*s*s and (s==1 or (a-b)%2==0):brute.add((a,b))
            assert groups==brute,(r,groups,brute)
        for A,B in sorted(groups):
            assert A*A+d*B*B==s*s*N
            c=[A,-3*d*B,-3*d*A,d*d*B]; h=gcd(*c)
            target=C**3*s**4//k;swap=not A
            if swap:c=c[::-1]
            i=len(forms)
            nr=dict(i=i,blk=r['idx'],A=A,B=B,swap=swap,target=target)
            if target%h==0:
                obs=0
                for m in (2,3,4,7,8,9,13,16,19,27,31,37,43):
                    def ok(u,v):
                        if s==2 and m%2==0 and (u-v)%2:return False
                        if (u*u+d*v*v)%gcd(m,C*s*s):return False
                        real=value(d,A,B,u,v); imag=B*(u**3-3*d*u*v*v)+A*(3*u*u*v-d*v**3)
                        return (real-target)%m==0 and not imag%gcd(m,d*target)
                    if not any(ok(u,v) for u in range(m) for v in range(m)):
                        obs=m;break
                nr['mod']=obs
                if not obs:
                    cs=[q//h for q in c];rhs=target//h
                    f=f'({cs[0]})*x^3+({cs[1]})*x^2+({cs[2]})*x+({cs[3]})'
                    nr['rhs']=rhs;cmd.append(f'iferr(print("ROW {i} ",alarm(5,thue(thueinit({f},1),{rhs}))),E,print("ERR {i} ",E));')
            forms.append(nr)
    (OUT/(NAME+'-thue.gp')).write_text('\n'.join(cmd+['quit()'])+'\n')
    (OUT/(NAME+'-forms.json')).write_text(json.dumps(forms,indent=1)+'\n')
    print('forms',len(forms),'require PARI',sum('rhs'in q for q in forms))
def finish():
    rows=json.loads((OUT/(NAME+'-forms.json')).read_text());bl=json.loads((OUT/(NAME+'-blocks.json')).read_text())
    sol=parse('-thue.log','ROW');assert set(sol)=={r['i'] for r in rows if 'rhs'in r}
    hits=[];raw=0
    for i,vs in sol.items():
        f=rows[i];r=bl[f['blk']];d,s,k,C,H=r['d'],r['s'],r['k'],r['C'],r['H']
        A,B=f['A'],f['B'];target=f['target']
        for a,b in vs:
            raw+=1
            u,v=(b,a) if f['swap'] else (a,b)
            assert value(d,A,B,u,v)==target
            if s==2 and (u-v)%2:continue
            zn=u*u+d*v*v
            imag=B*(u**3-3*d*u*v*v)+A*(3*u*u*v-d*v**3)
            if zn%(s*s*C) or imag%(d*target):continue
            y=imag//target;z=zn//(s*s*C)
            if not y or (k==2 and not y%2) or (k==1 and d%2 and y%2):continue
            n=d*y*y;assert n+1==k*k*H*z**3
            if k==2 and (n+1)%8:continue
            hits.append([i,n])
    summary=dict(d=sorted({r['d'] for r in bl}),R=LIM,norm_blocks=len(bl),forms=len(rows),pari_thue=len(sol),raw_thue_points=raw,positive_hits=hits)
    (OUT/(NAME+'-results.json')).write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)
dict(blocks=blocks,setup=setup,finish=finish)[sys.argv[1]]()
