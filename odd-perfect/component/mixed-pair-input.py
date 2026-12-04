from pathlib import Path
from math import prod,gcd
from bisect import bisect_right,bisect_left
import json
root=Path(__file__).resolve().parent
source=json.loads((root/'source-tails/k15-frontier.json').read_text())
prefix={tuple(ps[:i]) for ps,_,_ in source for i in range(1,len(ps)+1)}
bases=set()
for s in prefix:
    if len(s)<8:continue
    for i in range(len(s)):
        bases.add(s[:i]+s[i+1:])
stats={};counts=0;maxhi=0
with (root/'source-tails/mixed-pair-bases.txt').open('w') as f:
    for s in sorted(bases):
        A=prod(s);B=2*prod(p-1 for p in s);g=B-A
        if g<=0:continue
        k=len(s)+2;limit=(k+s[0]-2)//2
        if not any(d%gcd(A,B)==0 for d in range(1,limit+1,2)):continue
        low=max(3,B//g+1)
        high=(2*B-1)//g
        if s in prefix:high=min(high,s[-1]-1)
        if high<low:continue
        print(len(s),*s,low,high,file=f)
        maxhi=max(maxhi,high)
        counts+=high-low+1
        group=stats.setdefault(k,[0,0]);group[0]+=1;group[1]+=high-low+1
print(len(bases),stats,'raw',counts,'max',maxhi)
(root/'source-tails/mixed-pair-input.json').write_text(json.dumps(dict(bases=len(bases),bounds=stats,maxhi=maxhi,width=counts),indent=2))
