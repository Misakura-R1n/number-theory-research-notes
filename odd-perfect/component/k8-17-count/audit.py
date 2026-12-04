from pathlib import Path
from math import prod,isqrt,gcd
import hashlib,json,gzip,re
from collections import Counter
BASE=Path(__file__).resolve().parent
groups={'p263':['p263'],'p269':['p269'],'p353':['p353'],'p353-special':['s353-0','s353-22000','s353-44000']}
def rows_of(fname):
    return (tuple(map(int,l.split())) for l in (BASE/fname).read_text().splitlines())
def verify():
    primes=set();int_hits=[];summary={};tot=Counter()
    for scan,labels in groups.items():
        rows={(u,v,w):(A,a) for u,v,w,A,a,cost in rows_of(f'{scan}-deferred.txt')}
        done=set()
        for label in labels:
            raw=gzip.decompress((BASE/f'{label}-factors.jsonl.gz').read_bytes())
            info=json.loads((BASE/f'{label}.json').read_text())
            assert hashlib.sha256(raw).hexdigest()==info['factor_sha256']
            for l in raw.splitlines():
                u,v,w,fac=json.loads(l); K=(u,v,w); A,a=rows[K];assert K not in done;done.add(K)
                F=256*(u-1)*(v-1)*(w-1);R=255*u*v*w;h=gcd(F,R);assert 3%h==0 and h*A==F and h*a==R
                d=3//h;g=A-a;N=A*a-g*d
                assert prod(p**e for p,e in fac)==N
                D=[1];upper=isqrt(N-1)
                for p,e in fac:
                    assert e>0;primes.add(p);orig=D[:];y=1
                    for i in range(e):
                        y*=p
                        if y>upper:break
                        D.extend(x*y for x in orig if x<=upper//y)
                for x in D:
                    p,r=divmod(A+x,g)
                    if r or p<=w:continue
                    q,r=divmod(A+N//x,g)
                    if not r:
                        assert p<q and g*p*q==A*(p+q-1)-d
                        int_hits.append([u,v,w,p,q])
        assert done==set(rows)
        stats=dict((k,int(v)) for k,v in re.findall(r'(\w+)=(\d+)',(BASE/f'{scan}.log').read_text()));assert stats['deferred']==len(rows)
        chits=list(rows_of(scan+'-hits.txt'));assert len(chits)==stats['hits'];int_hits.extend(list(r) for r in chits)
        summary[scan]=stats;tot.update(stats)
    (BASE/'integer-hits.json').write_text(json.dumps(int_hits)+'\n')
    (BASE/'factor-primes.txt').write_text(''.join(str(p)+'\n' for p in sorted(primes)))
    summary['total']=dict(tot)
    (BASE/'audit.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('factor primes',len(primes),'integer hits',len(int_hits),'factored',tot['deferred'])
if __name__=='__main__':verify()
