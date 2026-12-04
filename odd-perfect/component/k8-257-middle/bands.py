import argparse,json,math
from pathlib import Path
from math import gcd,isqrt
BASE=['257-50000000.txt','257-12000000.txt','257-3000000.txt']
def rows(k):return [list(map(int,l.split())) for l in Path(BASE[k]).read_text().splitlines()]
def prime(n):return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
def known():
    rr=sum((rows(k) for k in range(3)),[])
    vals=[x[1] for x in rr]
    other=[p for p in range(65713,75408) if prime(p) and 3%gcd(65535*p,65536*(p-1))==0]
    assert vals==other
    return vals
def combine(k):
    vs=[r[1] for r in rows(k)]
    assert len(vs)==[31,138,438][k]
    assert all(Path(f'q{p}.json').is_file() for p in vs)
    merged=[]
    for p in vs:
        s=json.loads(Path(f'q{p}.json').read_text())
        assert s['p5']==p
        cur=Path(f'q{p}-deferred.txt').read_text().splitlines()
        assert len(cur)==s['stats']['deferred']
        assert len(cur)==len(set(tuple(map(int,x.split()[:3])) for x in cur))
        merged.extend(cur)
    Path(f'band{k}-deferred.txt').write_text(''.join(l+'\n' for l in merged))
    print(k,len(merged),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('k',type=int);a=ap.parse_args()
    known();combine(a.k)
