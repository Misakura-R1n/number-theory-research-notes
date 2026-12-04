"""Compare the two-region solver against complete small brute-force divisor searches."""

from collections import Counter
from math import gcd, isqrt
import importlib.util
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('three', HERE/'enumerate.py')
three = importlib.util.module_from_spec(spec)
spec.loader.exec_module(three)
total, regions, pairs = Counter(), Counter(), Counter()

for b in range(8, 710, 2):
    for h in range(1, min(90,b), 2):
        for p in (3,11,23):
            a = b-h
            g = gcd(h,b)
            for d in (5,7):
                if d%g:
                    continue
                n=a*b-h*d
                if n<=0:
                    continue
                results,unknown=three.solve(a,b,h,p,d,pow(b//g,-1,h//g),g,10**10,regions)
                assert not unknown
                wanted=set()
                for q in range(p+2,(b+isqrt(n))//h+1,2):
                    den=h*q-b
                    if den<=0:
                        continue
                    r,rem=divmod(b*(q-1)-d,den)
                    if not rem and r>q and r%2:
                        wanted.add((q,r))
                assert set(results)==wanted and len(results)==len(wanted), (a,b,p,d,results,wanted)
                total[g]+=1
                pairs[g]+=len(wanted)

result = dict(equations_by_gcd=total,matching_pairs_by_gcd=pairs,solver_trials=regions)
(HERE/'solver-verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)
