import math,json
from pathlib import Path
from functools import lru_cache
from collections import Counter
HERE=Path(__file__).resolve().parent
PROFILE=json.loads((HERE.parent/'extended-profiles.json').read_text())['rows']
B=116396280;BASE=360360;W=840;Q=B*W
primes=(2,3,5,7,11,13,17,19)
@lru_cache(None)
def dt(d):
    x=d;v=1
    for p in primes:
        e=0
        while x%p==0:e+=1;x//=p
        v*=e+1
    assert not x-1;return v
assert Q*Q<10**22-201
rows=[]; a0=a1=e0=e1=0
for prof in PROFILE:
    r=prof['r'];a=BASE*r
    rejected=[]; keep=set()
    for t in range(W):
        for j in range(1,201):
            d=math.gcd(a+B*t-j,Q)
            if 2*dt(d)>j+2:
                assert (a+B*t-j)%d==0 and d*d<10**22-j
                rejected.append([t,j,d]);break
        else:keep.add(t)
    masks=[]
    for i in range(W//math.gcd(W,64)):
        masks.append(f'{sum(1<<k for k in range(64) if (64*i+k)%W in keep):016x}')
    old=HERE.parent/f'full-{r}.txt'
    mid=HERE/'windows'/'10010000000000000000000-10020000000000000000000'/f'r-{r}.txt'
    rs=[int(t) for t in old.read_text().split()]
    es=[int(t) for t in mid.read_text().split()]
    a0+=len(rs);a1+=sum(t%W in keep for t in rs)
    e0+=len(es);e1+=sum(t%W in keep for t in es)
    rows.append(dict(r=r,retained=len(keep),excluded=rejected,aligned_64bit_masks=masks))
result=dict(W=W,modulus=Q,rows=rows,old_j13_input=a0,old_j13_remaining=a1,new_window1_extended_input=e0,new_window1_extended_remaining=e1)
(HERE/'smooth-wheel-840.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
print(a0,a1,e0,e1)
