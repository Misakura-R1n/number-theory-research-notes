"""Isolate all high-cost equations before the full linear scan finishes."""

from collections import Counter
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import importlib.util
import json
import sys

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('three',HERE/'enumerate.py')
three=importlib.util.module_from_spec(spec)
spec.loader.exec_module(three)
import numpy as np

raw=json.loads((HERE.parent/'k15-frontier.json').read_bytes())
prefixes={tuple(row[0][:i]) for row in raw for i in range(1,len(row[0])+1)}
jobs=[(s,*three.prime_bounds(s)) for s in sorted(prefixes)]
all_primes=three.primes_up_to(max(hi for _,_,_,_,hi in jobs))
unresolved=[]
stats=Counter()
for s,a,c,lo,hi in jobs:
    left=int(np.searchsorted(all_primes,np.int32(lo)))
    right=int(np.searchsorted(all_primes,np.int32(hi),side='right'))
    cap=10000 if right-left<=250 else 30000
    for pi in all_primes[left:right]:
        p=int(pi)
        a1,b=a*p,c*(p-1)
        h=b-a1
        # Monotonically decreasing in p: p(p-1)/(p-c/(c-a))^3.
        # Direct count plus trace count <= 2+(1+g)*sqrt(a1*b/h^3)/2.
        if 16*a1*b <= (cap-2)**2*h**3:
            break
        if s+(p,) in prefixes:
            continue
        g=gcd(a,p-1)
        for e in (5,7):
            if e%g or 2*e>=len(s)+7:
                continue
            stats['expensive_bound']+=1
            found,cost=three.solve(a1,b,h,p,e,pow(b//g,-1,h//g),g,0,Counter())
            if cost>cap:
                unresolved.append([s,p,e,cost])

unresolved.sort(key=lambda v:v[-1],reverse=True)
(HERE/'hard-equations.json').write_text(json.dumps(unresolved,separators=(',',':'))+'\n')
print('bound survivors',stats['expensive_bound'],'hard', len(unresolved),'naive effort',sum(r[-1] for r in unresolved),'worst',unresolved[:2],flush=True)
