from math import gcd
from pathlib import Path
from sympy import primerange
P3=17
for p4 in (263,269,353):
    R=255*p4;F=256*(p4-1);gap=F-R
    rows=[]
    for p5 in primerange(max(p4+1,F//gap+1),(4*F-1)//gap+1):
        if R*p5**4<=F*(p5-1)**4:break
        a,b=R*p5,F*(p5-1);g=b-a
        if 3%gcd(a,b):continue
        lo=max(p5+1,b//g+1);hi=(3*b-1)//g
        if lo>hi:continue
        rows.append((p4,p5,lo,hi))
    for name,S in [('main',[r for r in rows if r[:2]!=(353,929)]),('special',[r for r in rows if r[:2]==(353,929)])]:
        if S:
            Path(f'prefix{p4}-{name}.txt').write_text(''.join(' '.join(map(str,r))+'\n' for r in S))
            print(p4,name,len(S),max(r[3] for r in S),sum(r[3]-r[2] for r in S))
