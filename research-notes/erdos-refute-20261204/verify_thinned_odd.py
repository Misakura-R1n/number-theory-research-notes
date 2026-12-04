"""Recheck the reduced half by sparse period lifts without any SAT library."""
from pathlib import Path
from math import lcm
from hashlib import sha256
from check_lift273 import prime
import json


root=Path(__file__).resolve().parent
original={tuple(map(int,s.split())) for s in (root/'witness-half-no2.txt').read_text().splitlines()}
half=[tuple(map(int,s.split())) for s in (root/'class-exchange/thin-001.txt').read_text().splitlines()]
assert len(half)==len(dict(half))==583 and set(half)<=original
assert all(m>2 and prime(2*m+1) and 0<=a<m for m,a in half)
period=1
todo=list(half)
holes={0}
trace=[]
for scale in (332640,2,3,5,7,13,17):
    next_period=period*scale
    holes={r+j*period for r in holes for j in range(scale)}
    keep=[]
    for m,a in todo:
        if next_period%m:
            keep.append((m,a))
        else:
            holes={r for r in holes if r%m!=a}
    trace.append(len(holes))
    todo=keep
    period=next_period
assert not todo and not holes
full=[(4,0),(4,2)]+[(2*m,2*a+1) for m,a in sorted(half)]
path=root/'one-repeat-thinned.txt'
path.write_bytes(''.join(f'{m} {a}\n' for m,a in full).encode('ascii'))
record=dict(classes=len(full),distinct=len(dict(full)),trace=trace,
            period=lcm(*(m for m,a in full)),sha256=sha256(path.read_bytes()).hexdigest())
(root/'one-repeat-thinned.json').write_text(json.dumps(record,indent=2))
print(record)
