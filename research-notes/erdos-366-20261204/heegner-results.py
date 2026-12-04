from pathlib import Path
from collections import Counter
import re,json,ast,sys
root=Path(__file__).resolve().parent
limit=int(sys.argv[1])
rows=json.loads((root/f'heegner-{limit}.json').read_text())
log=(root/f'heegner-{limit}.log').read_text()
processed={};unresolved=[];hits=[];allnonempty=[]
for line in log.splitlines():
    if line.startswith('ERR '):
        _,idx,msg=line.split(' ',2);unresolved.append([int(idx),msg]);continue
    if not line.startswith('ROW '):continue
    _,idx,st=line.split(' ',2);idx=int(idx);vs=ast.literal_eval(st);processed[idx]=vs;r=rows[idx]
    d,A,B,s=r['d'],r['A'],r['B'],r['s']
    if vs:allnonempty.append([idx,d,r['R'],vs])
    for u,v in vs:
        f=A*u**3-3*d*B*u*u*v-3*d*A*u*v*v+d*d*B*v**3
        assert f==s**4
        if s==2 and (u-v)%2:continue
        nums=B*(u**3-3*d*u*v*v)+A*(3*u*u*v-d*v**3)
        if nums%s**4:continue
        y=nums//s**4
        if not y or y%d:continue
        x=y//d;n=d*y*y
        assert n+1==((A*A+d*B*B)//s**2)*((u*u+d*v*v)//s**2)**3
        hits.append([idx,d,x,n])
want={r['index'] for r in rows if 'coeffs'in r}
assert want==set(processed)|{r[0] for r in unresolved}
res=dict(limit=limit,forms=len(rows),local=sum(bool(r['mod']) for r in rows),content_obstruction=sum(not r['mod'] and 'coeffs'not in r for r in rows),gp_finished=len(processed),unresolved=unresolved,positive_hits=hits,nonempty=allnonempty,by_D={d:sum(r['d']==d for r in rows) for d in set(r['d'] for r in rows)})
(root/f'heegner-{limit}-results.json').write_text(json.dumps(res,indent=2)+'\n')
print({k:v for k,v in res.items() if k!='nonempty'});print('nonempty',len(allnonempty))
