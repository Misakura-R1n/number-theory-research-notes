"""Reconcile disjoint prime-window chunks, residual factors and independent PARI primality checks."""

from collections import Counter
from hashlib import sha256
from itertools import product
from math import gcd, prod
from pathlib import Path
from subprocess import run
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from check import GP

def read_lines(path):
    return [json.loads(s) for s in path.read_text().splitlines()]

hard=json.loads((HERE/'hard-equations.json').read_text())
factors=read_lines(HERE/'hard-factors-0-of-1.jsonl')
assert len(factors)==len(hard)==len({v['index'] for v in factors})
ns=sorted({u for row in factors for u,_ in row['factors']})
pari=f'v=[{",".join(map(str,ns))}]; print(sum(i=1,#v,isprime(v[i])));\n'
reply=run([GP,'-fq'],input=pari.encode(),capture_output=True,check=True)
assert reply.stdout.decode().strip()==str(len(ns)),reply
odd=[]
for row in factors:
    s,p,e,_=hard[row['index']]
    a,b=prod(s)*p,2*prod(v-1 for v in s)*(p-1); h=b-a; g=gcd(b,h)
    n=(a*b-h*e)//(g*g)
    fs=row['factors']
    assert n==row['N']==prod(u**v for u,v in fs) and all(v>0 for u,v in fs)
    b//=g; h//=g
    ds=[1]
    for u,v in fs:
        ds=[t*u**j for t in ds for j in range(v+1)]
    pairs=[]
    for x in ds:
        y=n//x
        if x>=y or (x+b)%h or (y+b)%h:
            continue
        q,r=(x+b)//h,(y+b)//h
        if q>p and q%2==r%2==1:
            pairs.append([q,r])
    assert sorted(pairs)==sorted(v[:2] for v in row['odd_pairs'])
    odd.extend(pairs)
chunks=['first250','mid','large','long']
all_stats=Counter(); closed=Counter(); actual=[]; hits=[]; start=0
for name in chunks:
    result=json.loads((HERE/name/'result.json').read_text())
    plan=result['plan']
    assert plan['lower']==start
    start=plan['upper']+1
    assert sum(result['prefixes'].values())==plan['selected_prefixes']
    assert result['counts']['first_rows']==plan['selected_prime_rows']
    assert plan['frontier_sha256']==sha256((HERE.parent/'k15-frontier.json').read_bytes()).hexdigest()
    actual.extend(read_lines(HERE/name/'deferred.jsonl'))
    hits.extend(read_lines(HERE/name/'hits.jsonl'))
    all_stats.update(result['counts']); closed.update(result['prefixes'])
assert sorted(actual)==sorted(hard)
assert all_stats['first_rows']==plan['total_first_primes'] and sum(closed.values())==plan['total_prefixes']
assert len(hits)==all_stats['prime_pairs']
data=json.loads((HERE.parent/'k15-frontier.json').read_bytes())
prefixes={tuple(row[0][:i]) for row in data for i in range(1,len(row[0])+1)}
summary=dict(chunks=chunks,total_prefixes=sum(closed.values()),rank_coverage=dict(sorted(Counter(len(s)+3 for s in prefixes).items())),
             new_work=all_stats,required_factor_rows=len(factors),factor_primes_proved_by_pari=len(ns),
             residual_odd_pairs=odd,prime_hits=hits,frontier_sha256=plan['frontier_sha256'])
(HERE/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
