import math,json
from pathlib import Path
from functools import cache
from collections import Counter
HERE=Path(__file__).resolve().parent
rows=json.loads((HERE.parent/'extended-profiles.json').read_text())['rows']
B=116396280;BASE=360360
@cache
def dt(d):
    val=1
    for p in (2,3,5,7,11,13,17,19):
        k=0
        while d%p==0:k+=1;d//=p
        val*=k+1
    assert d==1;return val
stages=[]
for W in (2,6,30,210,420,840):
    Q=B*W; assert Q*Q<10**22-201
    counts=Counter()
    for x in rows:
        a=BASE*x['r']
        for t in range(W):
            h=a+B*t
            for j in range(1,201):
                d=math.gcd(h-j,Q)
                if 2*dt(d)>j+2:
                    counts[j]+=1;break
            else:counts[0]+=1
    total=len(rows)*W
    stages.append({'W':W,'modulus':Q,'residues':total,'retained':counts[0],'test_j_max':200})
    print(W,total,counts[0],round(counts[0]/total,4),flush=True)
(HERE/'smooth-wheel-comparison.json').write_text(json.dumps(stages,indent=2)+'\n')
