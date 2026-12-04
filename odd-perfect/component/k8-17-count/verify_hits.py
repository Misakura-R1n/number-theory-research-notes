"""Verify all four remaining exact integer solutions using their stored factors."""
from pathlib import Path
from math import prod
import json
root=Path(__file__).resolve().parent
pairs=json.loads((root/'integer-hits.json').read_text())
witnesses=json.loads((root/'composites.json').read_text())
assert sorted(pairs)==sorted(r['tail'] for r in witnesses)
for r in witnesses:
    seq=[3,5,17]+r['tail'];x=r['composite'];d=r['divisor']
    assert seq==sorted(seq) and prod(seq)-2*prod(p-1 for p in seq)==3
    assert x in seq[-2:] and 1<d<x and x%d==0
print(len(witnesses),'verified composite endpoints')
