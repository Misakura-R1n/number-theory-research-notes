from pathlib import Path
from math import isqrt
import json, subprocess
from check import RS,B,H,L,HERE,REF,bounds
J=(1,2,3,4,5,6,8,9,10,12,18,20,24)
ps=[p for p in range(23,65522) if all(p%d for d in range(2,isqrt(p)+1))]
allowed={p:{j%p for j in J} for p in ps}
def good(n):
    return all(n%p not in allowed[p] for p in ps)
summary=[]
for i,r in enumerate(RS):
    folder=REF/f'rough-{143*r}.txt'
    ts=list(map(int,folder.read_text().split()))
    center=ts[(i*193+1142)%len(ts)]
    start=center-333; cnt=771
    arr=[t for t in range(start,start+cnt) if good(360360*r+B*t)]
    f=HERE/f'direct-{r}.txt'
    subprocess.run([str(HERE/'affine.exe'),str(r),str(start),str(cnt),str(f)],check=True,capture_output=True)
    actual=list(map(int,f.read_text().split()))
    assert center in arr and arr==actual
    summary.append(dict(r=r,first=start,count=cnt,rough=arr))
(HERE/'direct-controls.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
print(len(summary),'direct positive controls,',sum(x['count'] for x in summary),'individual integers,',sum(len(x['rough']) for x in summary),'survivors')
