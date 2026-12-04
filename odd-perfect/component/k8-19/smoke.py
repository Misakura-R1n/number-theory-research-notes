from collections import Counter
from math import gcd,isqrt
from pathlib import Path
from random import Random
import json,subprocess
from sympy import primerange,isprime
rng=Random(3519)
primes=list(primerange(3,100))
cases=set()
for i in range(2500):
    p,q=sorted(rng.sample(primes,2))
    m=p+q-1
    if gcd(p*q,m)!=1:continue
    g=pow(-p*q,-1,m)
    g+=m*rng.randrange(50)
    A=(g*p*q+1)//m;a=A-g
    cases.add((A,a))
for _ in range(1000):
    a=2*rng.randrange(10,1000)+1
    g=rng.randrange(1,100)
    if gcd(a,g)==1:cases.add((a+g,a))
data=''.join(f'{A} {a}\n' for A,a in sorted(cases))
r=subprocess.run(['smoke.exe'],input=data,text=True,capture_output=True,check=True)
assert not r.stderr
got={tuple(map(int,l.split())) for l in r.stdout.splitlines()}
exp=set();kinds=Counter()
for A,a in cases:
    g=A-a;N=A*a-g;cut=isqrt(N//g)
    for p in primerange(max(3,A//g+1),1+(A+isqrt(N))//g):
        q,rem=divmod(A*(p-1)-1,g*p-A)
        if not rem and q>p and isprime(q):
            exp.add((A,a,2,p,q));kinds['direct' if g*p-A<=cut else 'trace']+=1
assert got==exp,(got-exp,exp-got)
Path('smoke.json').write_text(json.dumps(dict(cases=len(cases),solutions=len(exp),breakdown=kinds),indent=2)+'\n')
print(Path('smoke.json').read_text())
