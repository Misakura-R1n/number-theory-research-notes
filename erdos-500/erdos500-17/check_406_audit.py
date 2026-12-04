"""Check exact coverage of the 16-point input and independent 17- and 18-point witnesses."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
root=HERE/"ext61"
parents=(HERE/"level-16.txt").read_bytes()
given={int(s,16) for s in parents.split()}
assert len(given)==len(parents.split())==958 and all(x.bit_count()==335 for x in given)
records=(root/"all-406.txt").read_bytes()
rows=[row.split() for row in records.splitlines()]
assert len(rows)==958 and {int(r[0],16) for r in rows}==given
assert all(len(r)==7 and r[-1]==b"0" for r in rows)
triples=list(combinations(range(16),3))
control=(root/"positive-405.log").read_text().split()
assert control[0]=="WITNESS" and int(control[1],16) in given
edges={t for k,t in enumerate(triples) if int(control[1],16)>>k&1}
adj=list(map(int,control[2:]))
assert len(adj)==16 and all(not (adj[i]>>i&1) for i in range(16))
assert all((adj[i]>>j&1)==(adj[j]>>i&1) for i,j in combinations(range(16),2))
edges|={(i,j,16) for i,j in combinations(range(16),2) if adj[i]>>j&1}
assert len(edges)==405 and all(not all(t in edges for t in combinations(q,3)) for q in combinations(range(17),4))
positive={}
for n,widths,count in [(17,(5,6,6),405),(18,(6,6,6),486)]:
    part=[i for i,s in enumerate(widths) for _ in range(s)]
    es=set()
    for t in combinations(range(n),3):
        c=Counter(part[v] for v in t)
        if len(c)==3 or any(c[j]==2 and c[(j+1)%3]==1 for j in range(3)):es.add(t)
    assert len(es)==count and all(not all(t in es for t in combinations(q,3)) for q in combinations(range(n),4))
    positive[n]={"triples":len(es),"parts":widths,"tetrahedra":0}
assert 18*405//15==486
audit={"parents":len(rows),"parents_sha256":sha256(parents).hexdigest(),"records_sha256":sha256(records).hexdigest(),
       "pivot_neighborhoods":sum(int(r[3]) for r in rows),"passing_capacity":sum(int(r[4]) for r in rows),
       "binary_search_nodes":sum(int(r[5]) for r in rows),"successful_406_extensions":0,
       "verified_405_control":True,"constructions":positive}
(root/"audit-406.json").write_text(json.dumps(audit,indent=2),encoding="utf8")
print(json.dumps(audit))
