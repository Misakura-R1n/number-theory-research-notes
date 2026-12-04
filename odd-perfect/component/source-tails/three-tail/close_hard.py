"""Factor the normalized positive integer on each residual row; save independently replayable factors."""

from math import gcd, isqrt, prod
from pathlib import Path
from hashlib import sha256
from itertools import product
from time import monotonic
import argparse
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import flint
from check import audit, proven_prime

ap=argparse.ArgumentParser()
ap.add_argument('--part',type=int,default=0)
ap.add_argument('--parts',type=int,default=1)
args=ap.parse_args()
data=(HERE/'hard-equations.json').read_bytes()
rows=json.loads(data)
target=HERE/f'hard-factors-{args.part}-of-{args.parts}.jsonl'
already={}
if target.exists():
    already={row['index']:row for row in map(json.loads,target.read_text().splitlines())}
started=monotonic()
with target.open('a') as output:
    for i,(s,p,d,cost) in enumerate(rows):
        if i%args.parts!=args.part or i in already:
            continue
        a=prod(s)*p
        b=2*prod(v-1 for v in s)*(p-1)
        h=b-a
        g=gcd(h,b)
        a,b,h,dn=a//g,b//g,h//g,d//g
        n=a*b-h*dn
        factors=[(int(u),int(e)) for u,e in flint.fmpz(n).factor()]
        assert prod(u**e for u,e in factors)==n and all(flint.fmpz(u).is_prime() for u,e in factors)
        assert d==dn*g
        res=[]
        for exponents in product(*(range(e+1) for u,e in factors)):
            x=prod(u**e for (u,_),e in zip(factors,exponents))
            if x*x>=n or (x+b)%h:
                continue
            q=(x+b)//h
            y=n//x
            if (y+b)%h:
                continue
            r=(y+b)//h
            if not(p<q<r) or not(q&1 and r&1):
                continue
            assert a*q*r-b*(q-1)*(r-1)==dn
            if proven_prime(q) and proven_prime(r):
                result=audit(tuple(s)+(p,q,r),d)
                print(result,flush=True)
            else:
                result=None
            res.append([q,r,result])
        row=dict(index=i,N=n,factors=factors,odd_pairs=res)
        output.write(json.dumps(row,separators=(',',':'))+'\n'); output.flush()
        if i%50==args.part:
            print('finished',i,round(monotonic()-started,2),flush=True)
