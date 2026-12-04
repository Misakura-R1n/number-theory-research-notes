from itertools import product
from math import gcd,prod
from functools import cache
from pathlib import Path
import ast,json,sys
from heegner import rfac
OUT=Path(__file__).resolve().parent
L=int(sys.argv[2]);R=int(sys.argv[3]);name=f'diagonal-{L}-{R}'
def types(limit):
    arr=[]
    for r in range(1,limit+1):
        ps=rfac(r)
        if ps is None:continue
        for exponents in product((1,2),repeat=len(ps)):
            a=prod(p**e for p,e in zip(ps,exponents))
            single=prod(p for p,e in zip(ps,exponents) if e==1)
            arr.append((r,a,single,ps))
    return arr
@cache
def cubes(m,g):return {u**3%m for u in range(0,m,g)}
def start():
    cases=[];queries={}
    for rl,a,single,pl in types(L):
        for rr,h,_,pr in types(R):
            if gcd(rl,rr)!=1:continue
            obs=None
            for m in sorted({2,3,4,5,7,8,9,11,13,16,19,25,27,31,37,43,*pl,*pr}):
                l1={h*x%m for x in cubes(m,gcd(m,rr))}
                l2={(1+a*u)%m for u in cubes(m,gcd(m,single))}
                if not l1&l2:obs=m;break
            row=dict(a=a,h=h,rad_a=rl,rad_h=rr,req_Z=single,local=obs)
            if not obs:
                pair=(max(a,h),min(a,h))
                row['idx']=queries.setdefault(pair,len(queries));row['flip']=(h< a)
            cases.append(row)
    cmd=['print(version());','default(parisizemax,400000000);']
    for (m,k),i in queries.items():
        cmd.append(f'iferr(print("ROW {i} ",alarm(4,thue(thueinit({m}*x^3-{k},1),1))),E,print("ERR {i} ",E));')
    (OUT/(name+'.gp')).write_text('\n'.join(cmd+['quit()'])+'\n')
    (OUT/(name+'.json')).write_text(json.dumps(cases,separators=(',',':'))+'\n')
    print('cases',len(cases),'unique GP',len(queries),'locally rejected',sum(c['local'] is not None for c in cases))
def finish():
    cases=json.loads((OUT/(name+'.json')).read_text())
    results={};errors={}
    for l in (OUT/(name+'.log')).read_text().splitlines():
        if l.startswith('ROW '):_,i,v=l.split(' ',2);results[int(i)]=ast.literal_eval(v)
        if l.startswith('ERR '):_,i,v=l.split(' ',2);errors[int(i)]=v
    assert set(results)|set(errors)=={r['idx'] for r in cases if 'idx'in r}
    hits=[];positive=[];reverse=[]
    for c in cases:
        if 'idx'not in c or c['idx'] in errors:continue
        for s,t in results[c['idx']]:
            y,z=(-t,-s) if c['flip'] else (s,t)
            assert c['h']*y**3-c['a']*z**3==1
            if y<1 or z<1:continue
            n=c['a']*z**3
            positive.append((n,c['a'],c['h'],z,y))
            if y%c['rad_h']==0 and z%c['req_Z']==0:hits.append([n,c['a'],c['h'],z,y])
            # The two known reverse pairs need appear even if a forward-only local test removes their orientations here.
    summ=dict(left_radical=L,right_radical=R,ordered_kernel_pairs=len(cases),local=sum(c['local'] is not None for c in cases),unique_gp=len(results),errors=errors,surviving_diophantine_positive_points_before_divisibility=positive,positive_witnesses=hits)
    (OUT/(name+'-results.json')).write_text(json.dumps(summ,indent=2)+'\n');print({k:v for k,v in summ.items() if k!='surviving_diophantine_positive_points_before_divisibility'},'before filters',len(positive))
if sys.argv[1]=='start':start()
else:finish()
