from collections import Counter
from itertools import combinations
from pathlib import Path
import json

root=Path(__file__).resolve().parent
models=json.loads((root/'fixed-extremal-18/kostochka-18.json').read_text())
n=18
triples=list(combinations(range(n),3))
def blockers(P,t):
    return [v for v in range(n) if v not in t and
            all(tuple(sorted((a,b,v))) in P for a,b in combinations(t,2))]
histograms=[]
total=Counter()
for model in models:
    mask=int(model['mask'],16)
    edges={t for i,t in enumerate(triples) if mask >> i & 1}
    assert len(edges)==486
    hist=Counter(len(blockers(edges,t)) for t in triples if t not in edges)
    assert sum(hist.values())==330
    print(model['rows_bottom_to_top'],dict(sorted(hist.items())))
    total.update(hist)
    histograms.append(dict(name=model['rows_bottom_to_top'],counts=hist))
print('total',dict(sorted(total.items())))
(root/'one-new-triple-obstructions.json').write_text(json.dumps(histograms,indent=2),encoding='utf8')
