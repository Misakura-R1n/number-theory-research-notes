import json, math, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def generate(n, first_bad):
    import sympy
    primes={}
    def prove(p):
        if str(p) in primes:return
        if p<=1000:
            assert p>=2 and all(p%j for j in range(2,math.isqrt(p)+1))
            primes[str(p)]={'trial':True}
            return
        factors={int(q):int(e) for q,e in sympy.factorint(p-1).items()}
        witnesses={}
        for q in factors:
            prove(q)
            witnesses[q]=next(a for a in range(2, p) if pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//q,p)-1,p)==1)
        primes[str(p)]={'factors':factors,'witness':witnesses}
    shifts=[]
    for j in range(1,first_bad+1):
        f={int(q):int(e) for q,e in sympy.factorint(n-j).items()}
        for q in f:prove(q)
        shifts.append(f)
    return dict(n=n,first_bad=first_bad,factorizations=shifts,primes=primes)
def verify(cert):
    proven=set()
    for key,record in sorted(cert['primes'].items(),key=lambda x:int(x[0])):
        p=int(key);assert p>=2
        if record.get('trial'):
            assert p<=1000 and all(p%j for j in range(2,math.isqrt(p)+1))
        else:
            factors={int(q):e for q,e in record['factors'].items()}
            assert all(q in proven and type(e) is int and e>0 for q,e in factors.items())
            assert math.prod(q**e for q,e in factors.items())==p-1
            for q in factors:
                a=record['witness'][str(q)]
                assert pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//q,p)-1,p)==1
        proven.add(p)
    assert len(cert['factorizations']) == cert['first_bad']
    for j,fac in enumerate(cert['factorizations'],1):
        f={int(q):e for q,e in fac.items()};assert all(q in proven and type(e) is int and e>0 for q,e in f.items())
        assert math.prod(q**e for q,e in f.items())==cert['n']-j
        d=math.prod(e+1 for e in f.values())
        assert (d>j+2)==(j==cert['first_bad'])
    return cert['n'],cert['first_bad']-1
if __name__=='__main__':
    file=ROOT/'best-prefix-certificate.json'
    if len(sys.argv)==3:
        file.write_text(json.dumps(generate(int(sys.argv[1]),int(sys.argv[2])),indent=2)+'\n',encoding='utf8')
    print('verified n, exact prefix:',verify(json.loads(file.read_text(encoding='utf8'))))
