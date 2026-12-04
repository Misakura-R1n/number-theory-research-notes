from pathlib import Path
import json
from collections import defaultdict,Counter
from itertools import groupby
from hashlib import sha256
here=Path(__file__).parent
def unite(rows):
    out=[]
    for a,b in sorted(rows):
        if out and a<=out[-1][1]+1:out[-1]=(out[-1][0],max(out[-1][1],b))
        else:out.append((a,b))
    return out
if __name__=='__main__':
    init=json.loads((here/'sharp-cells-5.json').read_text())
    uv=defaultdict(list)
    for r in init:uv[r['box_id'],r['u_lo'],r['u_hi']].append((r['v_lo'],r['v_hi']))
    vu=defaultdict(list)
    for (i,a,b),vs in uv.items():
        for c,d in unite(vs):vu[i,c,d].append((a,b))
    out=[dict(box_id=i,u_lo=a,u_hi=b,v_lo=c,v_hi=d) for (i,c,d),us in vu.items() for a,b in unite(us)]
    out.sort(key=lambda x:tuple(x.values()))
    def area(ll):return sum((x['u_hi']-x['u_lo']+1)*(x['v_hi']-x['v_lo']+1) for x in ll)
    assert area(out)==area(init)
    op=here/'sharp-merged-5.json'
    op.write_text(json.dumps(out,separators=(',',':')),encoding='utf8')
    print(len(init),len(out),area(out),op.stat().st_size,sha256(op.read_bytes()).hexdigest())
