from pathlib import Path
import json, math, collections
from merge_cells import unite
root=Path(__file__).resolve().parent
rows=json.loads((root/'sharp-merged-5.json').read_text());F=2**32;A=F-1;G=F*A;Q=10000
trace=[];hard=[]
for i,r in enumerate(rows):
 a,b,c,d=[r[k] for k in ('u_lo','u_hi','v_lo','v_hi')];ww=d-c+1
 if ww<=262144*a:continue
 T=G*(F+b)*(F+b-1)-3*b
 (trace if ww*max(0,T-c*d)<=Q*a*a*c*d else hard).append((i,r))
ev=collections.defaultdict(list)
for i,r in trace:
 ev[r['u_lo']].append((i,1));ev[r['u_hi']+1].append((i,0))
active=set();last=0
with (root/'trace-10000.txt').open('w',encoding='ascii') as f:
 for a,es in sorted(ev.items()):
  if active:
   print(last,a-1,len(active),file=f)
   for i in sorted(active): print(i,rows[i]['v_lo'],rows[i]['v_hi'],file=f)
  for i,t in es:
   if t:active.add(i)
   else:active.remove(i)
  last=a
ur=unite((r['u_lo'],r['u_hi']) for i,r in hard)
parts=[];buf=[];total=0;limit=1100000
for a,b in ur:
 while a<=b:
  h=min(b,a+limit-total-1);buf.append((a,h));total+=h-a+1;a=h+1
  if total==limit:parts.append(buf);buf=[];total=0
if buf:parts.append(buf)
dst=root/'factor-chunks';dst.mkdir(exist_ok=True)
for idx,buf in enumerate(parts):
 gp=f"""default(factor_proven,1);F=2^32;A=F-1;G=A*F;rows={str(buf).replace('(','[').replace(')',']')};primecnt=0;fact=0;divs=0;hitung=0;sol=0;
go()=
{{
 for(i=1,#rows, my(a=rows[i][1],b=rows[i][2]);
 forprime(p=F+a,F+b,primecnt++;
  if(3%gcd(A*p,F*(p-1)),next);
  fact++;my(u=p-F,T=G*p*(p-1)-3*u);
  fordiv(T,v,if(v>4194304 && (G+v)%u==0,divs++;
    my(q=F+(G+v)/u);if(q>p && isprime(q) && (A*p*q-3)%v==0,
     my(r=1+(A*p*q-3)/v);if(r>q,hitung++;if(isprime(r),
      if(A*p*q*r-F*(p-1)*(q-1)*(r-1)!=3,error("bad"));
      sol++;print("SOLUTION ",p," ",q," ",r)))))
  )
 ));
 print("COMPLETE ",{idx}," ",primecnt," ",fact," ",divs," ",hitung," ",sol);
}};
go();quit()
"""
 (dst/f'{idx:02}.gp').write_text(gp,encoding='ascii')
(root/'terminal-plan.json').write_text(json.dumps(dict(trace_indices=[i for i,r in trace],hard_indices=[i for i,r in hard],u_intervals=ur,chunks=parts),separators=(',',':')))
print(len(trace),len(hard),len(parts),sum(b-a+1 for a,b in ur))
