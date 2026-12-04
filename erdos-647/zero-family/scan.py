from pathlib import Path
import math, functools, json, subprocess, sys
import sympy as S
BASE = 151200
CUT = 10**22
J = [1,2,3,4,5,6,8,9,10,12,16,18,20,24]
ROOT = Path(__file__).resolve().parent

@functools.cache
def certify_prime(p):
    if p < 2:
        return False
    if p < 5000:
        return all(p % q for q in range(2, math.isqrt(p)+1))
    if not S.isprime(p):
        return False
    f = {int(q):int(e) for q,e in S.factorint(p-1).items()}
    assert math.prod(q**e for q,e in f.items()) == p-1
    assert all(certify_prime(q) for q in f)
    for q in f:
        for a in range(2,p):
            if pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//q,p)-1,p)==1:
                break
        else:
            return False
    return True

def tau(n):
    f={int(q):int(e) for q,e in S.factorint(n).items()}
    assert math.prod(q**e for q,e in f.items())==n
    assert all(certify_prime(q) for q in f)
    return math.prod(e+1 for e in f.values()),f

def run(label,p,boost,skip,count,jmax,gpu=False):
    B=math.lcm(BASE,math.prod(S.primerange(p+1)))*boost
    first=CUT//B+1+skip
    raw=ROOT/(label+'-raw.txt')
    cmd=[str(ROOT/'zero-sieve.exe'),str(B),str(first),str(count),str(jmax),'100000',str(raw)]
    if gpu: cmd=[sys.executable,str(ROOT/'zero-gpu.py'),str(B),str(first),str(count),str(jmax),'65521',str(raw)]
    summary=subprocess.run(cmd,check=True,capture_output=True,text=True).stdout.strip()
    print(summary,flush=True)
    js=[j for j in J if j<=jmax];hits=[]
    for line in raw.read_text().splitlines():
        t=int(line);n=B*t
        if not all(S.isprime(n//j-1) for j in js):
            continue
        assert all(certify_prime(n//j-1) for j in js)
        for j in range(1,501):
            if j in js:continue
            d,f=tau(n-j)
            if d>j+2:
                hits.append(dict(t=t,n=n,first_failing_shift=j,divisors=d,factors=f))
                break
        else: hits.append(dict(t=t,n=n,checked_prefix=500))
    row=dict(label=label,B=B,first_t=first,count=count,mandatory_prime_shifts=js,sieve=summary,hits=hits)
    (ROOT/(label+'-results.json')).write_text(json.dumps(row,indent=2)+'\n',encoding='utf8')
    print(label,'actual simultaneous prime tuples',len(hits),sorted((h.get('first_failing_shift',501)-1,h['n']) for h in hits)[-3:],flush=True)

if __name__=='__main__':
    groups=[
        ('p37-plain',37,1,185000000,2000000000,12),
        ('p31-extra7',31,7,0,2000000000,12),
        ('p37-extra7',37,7,0,2000000000,12),
        ('p29-extra77',29,77,0,2000000000,12),
        ('p41-plain',41,1,13000000,1000000000,12),
    ]
    for row in groups:
        run(*row)
