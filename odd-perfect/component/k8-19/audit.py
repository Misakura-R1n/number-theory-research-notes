"""Independent product and divisor traversal for the PARI certificate archives."""
from pathlib import Path
from math import prod,isqrt,gcd
import hashlib,json,gzip,re
from collections import Counter
BASE=Path(__file__).resolve().parent
def main():
    total=Counter();primes=set();integer_hits=[]
    for label,suffix in [('final97','97'),('final103','103'),('final107','107')]:
        rows={(u,v,w):(A,a) for u,v,w,A,a,cost in
              (map(int,x.split()) for x in (BASE/f'{label}-deferred.txt').read_text().splitlines())}
        dat=(BASE/f'proved{suffix}-factors.jsonl.gz').read_bytes()
        raw=gzip.decompress(dat)
        meta=json.loads((BASE/f'proved{suffix}.json').read_text())
        assert hashlib.sha256(raw).hexdigest()==meta['factor_sha256']
        found=set()
        for line in raw.splitlines():
            u,v,w,fac=json.loads(line); key=(u,v,w); A,a=rows[key];g=A-a
            assert key not in found;found.add(key)
            assert 3*A==288*(u-1)*(v-1)*(w-1) and 3*a==285*u*v*w and gcd(A,a)==1
            N=A*a-g;Z=[1]
            assert N==prod(p**e for p,e in fac) and all(e>0 for p,e in fac)
            for p,e in fac:
                primes.add(p)
                prev=list(Z)
                for j in range(1,e+1):
                    pj=p**j
                    if pj*pj>=N:break
                    Z.extend(x*pj for x in prev if x*pj<=isqrt(N-1))
            for x in Z:
                if x*x>=N or (A+x)%g!=0:continue
                p=(A+x)//g;q,rem=divmod(A+N//x,g)
                if rem or p<=w:continue
                assert g*p*q==A*(p+q-1)-1 and p<q
                # Check whether these integers are both prime directly in the GP replay.
                # This comparison is needed only for individual surviving pairs.
                total['integer_factor_rational_hits']+=1;integer_hits.append([u,v,w,p,q])
        assert found==set(rows)
        assert int(re.search(r'deferred=(\d+)',(BASE/f'{label}.log').read_text()).group(1))==len(rows)
        total['factored_leaves']+=len(rows)
    (BASE/'integer-hits.json').write_text(json.dumps(integer_hits)+'\n')
    print(dict(total),len(primes))
    (BASE/'factor-primes.txt').write_text(''.join(str(p)+'\n' for p in sorted(primes)))
if __name__=='__main__':main()

