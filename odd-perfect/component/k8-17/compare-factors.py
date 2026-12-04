from pathlib import Path
import gzip,hashlib,json,math
from collections import Counter
from sympy import factorint
ROOT=Path(__file__).resolve().parent
parts=['band300000-fact','band1000000-A','band1000000-B','hard14','hard65543','397-independent']
totals=Counter()
per=[];pairs=[];primes=set()
def digest_step(fac,upper):
    found=[1]
    for p,e in fac:
        old=found.copy()
        for power in range(1,e+1):
            multiple=p**power
            if multiple>upper:break
            m=upper//multiple
            found.extend(w*multiple for w in old if w<=m)
    return found
for part in parts:
    meta=json.loads((ROOT/f'{part}.json').read_text())
    assert meta['supports']==0
    records=[]
    for file in meta['inputs']:
        with (ROOT/file).open() as f:
            for l in f:
                row=tuple(map(int,l.split()))
                if meta['p4range'][0]<=row[0]<=meta['p4range'][1] and row[-1]>meta['cap']:records.append(row)
    records=sorted(records)[slice(*meta['slice'])]
    assert len(records)==meta['rows'] and len(set(row[:3] for row in records))==len(records)
    hash_fac=hashlib.sha256();hashed_inputs=hashlib.sha256()
    with gzip.open(ROOT/f'{part}-factors.jsonl.gz','rb') as facs:
        for prefix,line in zip(records,facs,strict=True):
            hash_fac.update(line)
            f4,f5,p,B,M,_=prefix
            hashed_inputs.update(('go('+','.join(map(str,prefix[:5]))+');\n').encode('ascii'))
            a,b,z,fac=json.loads(line)
            assert (a,b,z)==(f4,f5,p)
            F=256*(f4-1)*(f5-1)*(p-1);R=255*f4*f5*p
            h=math.gcd(F,R)
            assert h in (1,3) and (F//h,R//h)==(B,M)
            c=B-M;N=B*M-(3//h)*c;ub=math.isqrt(N-1)
            assert math.prod(q**e for q,e in fac)==N and all(e>=1 for q,e in fac)
            assert len(fac)==len({q for q,e in fac})
            primes.update(q for q,e in fac)
            for x in digest_step(fac,ub):
                q,rem=divmod(B+x,c)
                if rem or q<=p:continue
                r,rem=divmod(B+N//x,c)
                if rem:continue
                assert r>q and (c*q-B)*(c*r-B)==N
                z=[3,5,17,f4,f5,p,q,r]
                assert math.prod(z)-2*math.prod(i-1 for i in z)==3
                witness=None
                for tail in (q,r):
                    ff=factorint(tail)
                    div=next((int(v) for v in ff if 1<int(v)<tail),None)
                    if div:
                        assert tail%div==0
                        witness=[int(tail),div];break
                assert witness, z
                pairs.append(dict(seq=z,composite=witness))
    assert hash_fac.hexdigest()==meta['factor_sha256'] and hashed_inputs.hexdigest()==meta['sha256']
    per.append((part,len(records)))
    print(part,len(records),len(pairs),flush=True)
rootresult=dict(parts=per,leaves=sum(n for _,n in per),integer_pairs=pairs,distinct_factor_primes=len(primes))
(ROOT/'independent-factors.json').write_text(json.dumps(rootresult,indent=2))
(ROOT/'factor-primes.txt').write_text(''.join(str(p)+'\n' for p in sorted(primes)))
