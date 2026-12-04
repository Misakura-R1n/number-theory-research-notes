"""Materialise private-point examples for the Hall obstruction."""
import json
from math import gcd
from functools import reduce
from exchange import HERE,ROOT,Universe
z=json.loads((HERE/'one-for-one-hall.json').read_text())
rows=[]
for s,f in enumerate([HERE/'thin-001.txt',ROOT/'checked-half-no3-5040.txt']):
    data=dict(tuple(map(int,w.split())) for w in f.read_text().splitlines())
    u=Universe(list(data.items()))
    for side,m,bound in z['obstructing_tokens']:
        if side!=s:continue
        xs=[];got=u.exact_hull(m,m,data[m],xs)
        assert got[0]==bound==reduce(gcd,(x-xs[0] for x in xs[1:]))
        for x in xs:assert [k for k,r in data.items() if x%k==r]==[m]
        rows.append(dict(side=s,modulus=m,residue=data[m],points=xs))
    u.close()
(HERE/'hall-certificate.json').write_text(json.dumps(dict(rows=rows,labels=z['available_labels']),indent=2),encoding='utf8')
