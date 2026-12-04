"""Check that the independent f-factor per-parent reports cover the entire 15-point catalogue."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
root=HERE/"ext61"
source=(HERE/"level-15.txt").read_bytes()
masks=[int(x,16) for x in source.split()]
assert len(masks)==len(set(masks))==24000
assert Counter(mask.bit_count() for mask in masks)=={273:23712,274:280,275:8}
result={"input_sha256":sha256(source).hexdigest(),"families":{}}
for size in (273,274):
    filename=root/f"all-{size}.txt"
    rows=[line.split() for line in filename.read_text().splitlines()]
    seen=[int(line[0],16) for line in rows]
    assert set(seen)=={x for x in masks if x.bit_count()==size} and len(seen)==len(set(seen))
    assert all(int(row[4])==0 for row in rows)
    result["families"][size]={"parents":len(rows),"degree_vectors":sum(int(row[1]) for row in rows),
                    "viable":sum(int(row[2]) for row in rows),"nodes":sum(int(row[3]) for row in rows),
                    "sha256":sha256(filename.read_bytes()).hexdigest()}
maximum=[int(x,16) for x in (HERE/"maximum-chain/level-15.txt").read_text().split()]
assert set(maximum)=={x for x in masks if x.bit_count()==275}
proofs=[]
for index in range(len(maximum)):
    pre=root/f"sat-{index}-min6-sym12"
    result_file=json.loads(Path(str(pre)+".json").read_text())
    assert result_file["satisfiable"] is False and result_file["drat_verified"] is True
    assert b"s VERIFIED" in Path(str(pre)+".checked").read_bytes()
    proofs.append({ext:sha256(Path(str(pre)+"."+ext).read_bytes()).hexdigest()
                   for ext in ("cnf","drat","checked")})
result["families"][275]={"parents":len(maximum),"verified_proofs":proofs}
parts=[j for j,s in enumerate((5,5,6)) for _ in range(s)]
edges=set()
for t in combinations(range(16),3):
    c=Counter(parts[i] for i in t)
    if len(c)==3 or any(c[i]==2 and c[(i+1)%3]==1 for i in range(3)):edges.add(t)
assert len(edges)==335
assert all(not all(t in edges for t in combinations(q,3)) for q in combinations(range(16),4))
result["lower_bound"]={"parts":[5,5,6],"edges":len(edges),"tetrahedra":0}
(root/"audit-336.json").write_text(json.dumps(result,indent=2),encoding="utf8")
for size,data in result["families"].items():
    print(size, {k:v for k,v in data.items() if k!="verified_proofs"})
