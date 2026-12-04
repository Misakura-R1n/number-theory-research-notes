from itertools import combinations
from pathlib import Path
import json
from trade_components import Catalogue

base=Path(__file__).resolve().parent
cat=Catalogue(17)
T=list(combinations(range(17),3))
idx={t:i for i,t in enumerate(T)}
Q=[sum(1<<idx[t] for t in combinations(q,3)) for q in combinations(range(17),4)]
old={int(t,16) for t in (base/'direct19/seeds17.txt').read_text().splitlines()}
allforms=set();result={}
for size in ('665','755','764'):
    forms=set()
    for t in (base/f'ferrers-{size}.txt').read_text().splitlines():
        H=int(t,16)
        assert H.bit_count()==405 and all(q&H!=q for q in Q)
        assert min(sum((H>>i)&1 for i,x in enumerate(T) if v in x) for v in range(17))>=71
        forms.add(cat.canon(H))
    result[size]=dict(representatives=len(forms),novel=len(forms-old))
    allforms|=forms
result['union']=len(allforms);result['new']=len(allforms-old)
(base/'ferrers-17-new.txt').write_text(''.join(f'{h:x}\n' for h in sorted(allforms-old)))
print(result)

