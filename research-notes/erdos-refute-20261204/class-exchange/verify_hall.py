"""Check the private-point Hall certificate using integer arithmetic alone."""
from pathlib import Path
from functools import reduce
from math import gcd,isqrt
import json
here=Path(__file__).resolve().parent
sets=[dict(tuple(map(int,l.split())) for l in f.read_text().splitlines()) for f in (here/'thin-001.txt',here.parent/'checked-half-no3-5040.txt')]
z=json.loads((here/'hall-certificate.json').read_text());available=set();records=set()
for row in z['rows']:
    s,m,a,xs=(row[k] for k in ('side','modulus','residue','points'))
    assert sets[s][m]==a and (s,m) not in records;records.add((s,m))
    for x in xs:assert [k for k,r in sets[s].items() if x%k==r]==[m]
    bound=reduce(gcd,(x-xs[0] for x in xs[1:]));assert bound>0
    for d in range(2,bound+1):
        if bound%d==0 and all((2*d+1)%p for p in range(2,isqrt(2*d+1)+1)):available.add(d)
assert available==set(z['labels'])
assert len(records)==49 and len(available)==26
print(f'{len(records)} private point groups, {len(available)} admissible labels, deficiency {len(records)-len(available)}')
