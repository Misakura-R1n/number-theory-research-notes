"""Enumerate all exceptional projections of a four-term core extended by a real q."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from collections import Counter
import json
import sys

from search import mask_of, search

core = tuple(map(int,sys.argv[1:5]))
assert len(core)==4 and mask_of(core)
bound = 6*sum(core)
one_span = {sum(v*x for v,x in zip(c,core)) for c in product((-1,0,1), repeat=4)}
assert sum(t>0 for t in one_span)<32
exceptional = {Fraction(a,b) for a in range(1,bound+1) for b in range(1,7)}
representatives = sorted(exceptional | {Fraction(bound+1)})
out = []
for q in representatives:
    B = tuple(sorted([q.denominator*x for x in core]+[q.numerator]))
    if not mask_of(B):
        continue
    result = search(B,32,50000)
    out.append({"q":str(q), **result})
    if result['outcome']=='found':
        break
here=Path(__file__).resolve().parent
info=dict(core=core,exceptional_upper=bound,exceptions_tested=len(representatives)-1,
          core_positive_span=sum(t>0 for t in one_span),cases=out)
(here/('core-'+'-'.join(map(str,core))+'.json')).write_text(json.dumps(info),encoding='utf-8')
print(core,len(representatives),len(out),Counter(z['outcome'] for z in out),
      sum(z['nodes'] for z in out),flush=True)
