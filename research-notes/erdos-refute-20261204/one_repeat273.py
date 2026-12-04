"""Build and verify a full covering with modulus 4 occurring twice."""
from collections import Counter
from hashlib import sha256
from math import lcm
from pathlib import Path
import json
from check_lift273 import check, prime


folder=Path(__file__).resolve().parent
half,remainder=check(folder/'sparse-no2-332640.json',False,{2})
assert not remainder and len(half)==665
rows=[(4,0),(4,2)]+[(2*m,2*a+1) for m,a in sorted(half.items())]
counts=Counter(d for d,r in rows)
assert [(m,v) for m,v in counts.items() if v>1]==[(4,2)]
assert all(prime(d+1) and d+1>=5 and 0<=r<d for d,r in rows)
assert rows[:2]==[(4,0),(4,2)]
assert {(d//2,(r-1)//2) for d,r in rows[2:] if r%2}==set(half.items())
period=lcm(*(d for d,r in rows))
out=folder/'one-repeat-original.txt'
out.write_bytes(''.join(f'{d} {r}\n' for d,r in rows).encode('ascii'))
summary=dict(classes=len(rows),distinct=len(counts),repeated=[4,2],period=period,
             sha256=sha256(out.read_bytes()).hexdigest())
(folder/'one-repeat-original.json').write_text(json.dumps(summary,indent=2))
print(summary)
