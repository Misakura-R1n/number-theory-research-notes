from pathlib import Path
import json,ast
from search import value
rows=json.loads(Path('odd7.json').read_text());need={r['i'] for r in rows if 'rhs' in r}
seen=set(); hits=[];sols=[]
for line in Path('odd7.log').read_text().splitlines():
    assert not line.startswith('ERR'),line
    if not line.startswith('ROW'):continue
    _,s,vs=line.split(' ',2);i=int(s);seen.add(i);r=rows[i];A=r['A'];B=r['B'];d=7
    for u,v in ast.literal_eval(vs):
        assert value(d,A,B,u,v)==8
        if (u-v)%2:continue
        Y=B*(u**3-3*d*u*v*v)+A*(3*u*u*v-d*v**3)
        if Y%8:continue
        y=Y//8;sols.append([i,u,v,y])
        if y%2==0 or y%7:continue
        n=7*y*y
        assert n+1==4*((A*A+d*B*B)//4)*((u*u+d*v*v)//4)**3
        hits.append([i,n])
assert need==seen
print('rows',len(rows),'local',len(rows)-len(need),'PARI',len(seen),'half-integral candidates',len(sols),'hits',hits)
Path('odd7-results.json').write_text(json.dumps(dict(forms=len(rows),pari=len(seen),local=len(rows)-len(need),integral_candidates=sols,hits=hits),indent=2)+'\n')
