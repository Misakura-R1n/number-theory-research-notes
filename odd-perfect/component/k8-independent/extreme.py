from math import gcd,isqrt,prod
from collections import Counter
from pathlib import Path
import sys,json
from fractions import Fraction
from sympy import nextprime,primerange,divisors,isprime
D=int(sys.argv[1]);F0=int(sys.argv[2]);BUDGET=int(sys.argv[3]);root=Path(__file__).resolve().parent
counts=Counter();sols=[]; large=[]; maxF=0
def record(s):
    R=prod(s)
    assert R-2*prod(x-1 for x in s)==D
    ts=[]
    for p in s:
        a=p
        while a<2*R:a*=p
        ts.append(a)
    h=prod(Fraction(p*(a-1),(p-1)*a) for p,a in zip(s,ts))
    w=next((p for p,a in zip(s,ts) if h*(a-p)/(a-1)>=2),None)
    sols.append([s,w])
def walk(S,R,F):
    global maxF
    t=8-len(S);g=F-R;lo=S[-1]+1
    assert g>0
    counts['prefix']+=1
    if gcd(R,F) not in (1,D):return
    maxF=max(maxF,F)
    if t==2:
        counts['two']+=1
        start=max(lo,F//g+1)
        stop=(F+isqrt(F*R))//g
        if start>stop:return
        if stop-start<=1200:
            for p0 in primerange(start,stop+1):
                p=int(p0);q,z=divmod(F*(p-1)-D,g*p-F)
                if not z and q>p and isprime(q):record(S+[p,q])
        else:
            value=F*R-g*D
            if value.bit_length()>82:
                large.append([S,R,F,g,start,stop]);return
            for x in divisors(value):
                if x*x>=value:break
                if (F+x)%g:continue
                p=(F+x)//g
                if p<start or not isprime(p):continue
                q,z=divmod(F+value//x,g)
                if not z and q>p and isprime(q):record(S+[p,q])
        return
    stop=(t*F-1)//g
    low=max(lo,F//g+1)
    if stop-low>BUDGET:
        large.append([S,R,F,g,low,stop]);return
    p=int(nextprime(low-1))
    while p<=stop:
        Rp=R*p;Fp=F*(p-1)
        if Rp*p**(t-1)<=Fp*(p-1)**(t-1):break
        if gcd(Rp,Fp) in (1,D):walk(S+[p],Rp,Fp)
        p=int(nextprime(p))
walk([F0],F0,2*(F0-1))
data=dict(D=D,first=F0,counts=dict(counts),capped=len(large),support=sols,large=large,maxF=maxF)
(root/f'extreme-{D}-{F0}-{BUDGET}.json').write_text(json.dumps(data,indent=2)+'\n')
print({k:v for k,v in data.items() if k!='large'});print('large examples',large[:5])
