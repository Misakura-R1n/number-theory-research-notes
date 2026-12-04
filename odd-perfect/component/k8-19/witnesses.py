from pathlib import Path
from math import prod
from sympy import factorint
import json
S=json.loads(Path('integer-hits.json').read_text())
for lab in ['final97','final103','final107']:
    S+=[list(map(int,l.split())) for l in Path(f'{lab}-hits.txt').read_text().splitlines()]
out=[]
for ctx in S:
    p,q=ctx[-2:]
    found=next(((x,i) for x in [p,q] for i in range(2,10001) if x%i==0 and i<x),None)
    if found is None:
        for x in [p,q]:
            di=factorint(x)
            if len(di)>1 or next(iter(di))!=x:
                found=x,int(next(iter(di)))
                break
    assert found
    x,m=found
    assert 1<m<x and x%m==0
    out.append(dict(tail=ctx,composite=x,divisor=m))
Path('composites.json').write_text(json.dumps(out,indent=2)+'\n')
print(len(S),len(out))
