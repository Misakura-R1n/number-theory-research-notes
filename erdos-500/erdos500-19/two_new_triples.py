"""Certify pairs of added triples whose forbidden tetrahedra can be repaired independently."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

base=Path(__file__).resolve().parent
models=json.loads((base/'fixed-extremal-18/kostochka-18.json').read_text())
triples=list(combinations(range(18),3))
index={t:i for i,t in enumerate(triples)}

def block_masks(parent,t):
    out=[]
    for v in range(18):
        if v in t: continue
        sides=[tuple(sorted((a,b,v))) for a,b in combinations(t,2)]
        if all(s in parent for s in sides):
            out.append(sum(1<<index[s] for s in sides))
    return out

def separate(unions,blocks):
    for candidate in unions:
        count=0
        for b in blocks:
            if not b & candidate:
                count+=1
                if count==3: return True
    return False

def audit(model):
    mask=int(model['mask'],16)
    parent={t for i,t in enumerate(triples) if mask>>i&1}
    missing=[t for t in triples if t not in parent]
    faces=[block_masks(parent,t) for t in missing]
    unions=[[a|b|c for a,b,c in combinations(blocks,3)] for blocks in faces]
    counts=Counter()
    remaining=[]
    for i,j in combinations(range(len(missing)),2):
        if min(len(faces[i]),len(faces[j]))<3:
            counts['fewer_than_three']+=1
        elif separate(unions[i],faces[j]):
            counts['two_disjoint_repairs']+=1
        else:
            counts['overlapping_repairs']+=1
            remaining.append([missing[i],missing[j]])
    assert sum(counts.values())==54285
    return dict(colors=model['rows_bottom_to_top'],counts=counts,remaining=remaining)

if __name__=='__main__':
    report=[audit(model) for model in models]
    total=Counter()
    for row in report:
        print(row['colors'],row['counts'])
        total.update(row['counts'])
    print('total',total)
    (base/'two-extra-certificates.json').write_text(json.dumps(report),encoding='utf8')

