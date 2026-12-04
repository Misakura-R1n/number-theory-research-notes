import json
from pathlib import Path
from math import prod
R=Path(__file__).resolve().parent
pairs=json.loads((R/'integer-hits.json').read_text())
for lab in ['final97','final103','final107']:
    pairs.extend(list(map(int,l.split())) for l in (R/f'{lab}-hits.txt').read_text().splitlines())
w=json.loads((R/'composites.json').read_text())
assert sorted(pairs)==sorted(a['tail'] for a in w)
for row in w:
    seq=[3,5,19]+row['tail'];x=row['composite'];f=row['divisor']
    assert seq==sorted(seq) and prod(seq)-2*prod(i-1 for i in seq)==3
    assert x in seq[-2:] and 1<f<x and x%f==0
print(len(w),'integer hits have nontrivial factors')
