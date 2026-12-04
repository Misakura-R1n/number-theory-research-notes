import json
from fractions import Fraction
from math import prod
from pathlib import Path
D=Path(__file__).resolve().parent
raw=json.loads((D.parent/'k8-17/optimal-small-examples.json').read_text())
items=[]
for row in raw:
    ps=row['S'];ex=row['witness']['exponents'];R=prod(ps);N=prod(p**e for p,e in zip(ps,ex))
    sigma=prod((p**(e+1)-1)//(p-1) for p,e in zip(ps,ex))
    components={p:p**(e+1) for p,e in zip(ps,ex)}
    fails2=[p for p,h in components.items() if h<2*R]
    fails1=[p for p,h in components.items() if h<R]
    deltadelete={p:2*(N//p)-(sigma//((p**(e+1)-1)//(p-1)))*((p**e-1)//(p-1)) for p,e in zip(ps,ex)}
    assert sigma>=2*N and min(deltadelete.values())>0 and min(components.values())==row['X']
    items.append(dict(R=R,k=len(ps),primes=ps,exponents=ex,components=components,failing_R=fails1,
                      failing_2R=fails2,failing_2R_count=len(fails2),ratio=str(Fraction(min(components.values()),R)),D=R-2*prod(p-1 for p in ps)))
    if not fails1:print(R, 'fails2',[(p,components[p]) for p in fails2], 'ge2', [p for p in ps if p not in fails2])
(D/'key-examples.json').write_text(json.dumps(items,indent=2)+'\n')
