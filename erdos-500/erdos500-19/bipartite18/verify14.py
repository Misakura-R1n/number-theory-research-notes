"""Replay the finite obstruction independently using triple bitset intersections."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import perf_counter
import json
import struct

here=Path(__file__).resolve().parent
source=here.parents[1]/"erdos500-18"/"level-14.txt"
certificate=here/"local-obstructions.bin"
ts=list(combinations(range(14),3))
pairs=list(combinations(range(14),2))
pair_masks={p:sum(1<<i for i,t in enumerate(ts) if set(p)<=set(t)) for p in pairs}
forbidden=[]
for t in ts:forbidden.append([pair_masks[p] for p in combinations(t,2)])
records=certificate.read_bytes()
di=sha256();counts=Counter();by_size=Counter();start=perf_counter()
with source.open("rb") as table:
    for row,raw in enumerate(table):
        di.update(raw)
        mask=int(raw,16);n=mask.bit_count()
        assert 218<=n<=220 and mask.bit_length()<=len(ts)
        by_size[n]+=1
        code=struct.unpack_from("<H",records,2*row)[0]
        if code<91:
            assert (mask&pair_masks[pairs[code]]).bit_count()<=4
            counts["pair"]+=1
        else:
            j=code-91
            assert 0<=j<len(ts) and mask>>j&1
            assert sum((mask&m).bit_count() for m in forbidden[j])<=17
            counts["triple"]+=1
assert 2*(row+1)==len(records) and by_size=={218:2887962,219:34458,220:286}
meta=json.loads((source.with_suffix(".json")).read_text())
assert di.hexdigest()==meta["sha256"]
result=dict(catalogue=source.name,sha256=di.hexdigest(),counts=dict(counts),by_edges=dict(by_size),
            witnesses_sha256=sha256(records).hexdigest(),seconds=round(perf_counter()-start,2))
(here/"certificate-checked.json").write_text(json.dumps(result,indent=2),encoding="utf8")
print(result)
