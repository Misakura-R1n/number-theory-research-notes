from collections import Counter
from pathlib import Path
from math import prod,gcd,isqrt
import json,hashlib,gzip
from bands import known,rows

def main():
    allq=known();factors=set();pairs=[];bands=[]
    total=Counter()
    for k in range(3):
        RDS=rows(k);seeds=[r[1] for r in RDS];assert seeds
        fst=Counter();init=Counter();ref=Counter();times=[]
        for p in seeds:
            r=json.loads(Path(f'q{p}.json').read_text())
            fst.update(r['stats']);init.update(r['initial']);ref.update(r['refined']);times.append(r['seconds'])
            assert not Path(f'q{p}-hits.txt').read_bytes()
        ls=[tuple(map(int,l.split())) for l in Path(f'band{k}-deferred.txt').read_text().splitlines()]
        prefixes={r[:3]:r[3:5] for r in ls};assert len(prefixes)==fst['deferred']==len(ls)
        raw=gzip.decompress(Path(f'band{k}-factors.jsonl.gz').read_bytes())
        meta=json.loads(Path(f'band{k}.json').read_text())
        assert hashlib.sha256(raw).hexdigest()==meta['factor_sha256']
        done=set()
        for l in raw.splitlines():
            u,v,p,fac=json.loads(l);K=(u,v,p);assert u==257 and v in seeds and K not in done
            done.add(K);A,a=prefixes[K]
            F=65536*(v-1)*(p-1);R=65535*v*p;h=gcd(F,R)
            assert h in (1,3) and F==A*h and R==a*h
            g=A-a;d=3//h;N=A*a-g*d
            Z=[1];ub=isqrt(N-1)
            assert N==prod(q**e for q,e in fac) and all(e>=1 for q,e in fac)
            for q,e in fac:
                factors.add(q);old=Z[:];j=1
                for _ in range(e):
                    j*=q
                    if j>ub:break
                    Z.extend(x*j for x in old if x<=ub//j)
            for x in Z:
                q,err=divmod(A+x,g)
                if err or q<=p:continue
                t,err=divmod(A+N//x,g)
                if err:continue
                assert t>q and g*q*t==A*(q+t-1)-d
                pairs.append([u,v,p,q,t])
        assert done==set(prefixes)
        bands.append(dict(k=k,number=len(seeds),first=seeds[0],last=seeds[-1],stats=fst,initial=init,refined=ref))
        total.update(fst)
    assert dict(total)==json.loads(Path('replay.json').read_text())['stats']
    for z in pairs:
        seq=[3,5,17]+z;assert prod(seq)-2*prod(q-1 for q in seq)==3
    Path('factor-primes.txt').write_text(''.join(str(q)+'\n' for q in sorted(factors)))
    Path('integer-hits.json').write_text(json.dumps(pairs)+'\n')
    result=dict(bands=bands,totals=total,prime_factors=len(factors),integer_hits=len(pairs))
    Path('audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(len(allq),total['deferred'],len(factors),len(pairs))
if __name__=='__main__':main()
