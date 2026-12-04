from pathlib import Path
import json,sys,subprocess,os
from collections import Counter
from sympy import kronecker_symbol, primerange
root=Path(__file__).resolve().parent
boxes=json.loads((root/'initial-boxes.json').read_text())
F=2**32; A=F-1; G=A*F; Delta=(G*(2*F-1)-3)**2-4*G**3
umax, vmax = [int(v) for v in sys.argv[1:3]]
urows=sorted(set((a,min(b,umax)) for a,b,c,d in boxes if a<=umax and b>10000))
vrows=sorted(set((c,min(d,vmax)) for a,b,c,d in boxes if b>umax and c<=vmax and d>100001))
bad=[int(l) for l in primerange(3,2500) if G%l and kronecker_symbol(Delta,l)==-1]
def gpvector(rows): return str([list(x) for x in rows]).replace(' ','')
src=f"""default(factor_proven,1);
F=2^32;A=F-1;G=A*F;H=G*(2*F-1)-3;delta=H^2-4*G^3;
if(!isprime(75467368776168593615915284652221021)||delta!=3^3*167*75467368776168593615915284652221021,error("disc"));
us={gpvector(urows)};vs={gpvector(vrows)};bad={str(bad).replace(' ','')};
sol=0; pu=0;fu=0; qu=0; nv=0; wheel=0; fv=0; qv=0;
test(u,v)=
{{
  if((G+v)%u,return(0));
  my(p=F+u,q=F+(G+v)/u,R=A*p*q);
  if(p>=q || (R-3)%v,return(0));
  my(r=1+(R-3)/v);
  if(q>=r || !isprime(p) || !isprime(q) || !isprime(r),return(0));
  if(A*p*q*r-F*(p-1)*(q-1)*(r-1)!=3,error("identity"));
  print("SOLUTION ",p," ",q," ",r);sol++; return(1);
}};
runu()=
{{
  for(i=1,#us,my(B=us[i]);forprime(p=F+max(10001,B[1]),F+B[2],my(u=p-F);
    pu++;if(3%gcd(A*p,F*(p-1)),next);fu++;my(T=G*p*(p-1)-3*u);
    fordiv(T,v,if(v>100001 && (G+v)%u==0,qu++;test(u,v)))
  ));
  print("UDONE ",pu," ",fu," ",qu," ",sol);
}};
runv()=
{{
  my(mask=vector({vmax},i,1));for(j=1,#bad,forstep(v=bad[j],{vmax},bad[j],mask[v]=0));
  for(i=1,#vs,my(B=vs[i],lo=max(B[1],100002));lo+=1-lo%2;
    forstep(v=lo,B[2],2,nv++;if(3%gcd(G,v)||!mask[v],next);wheel++;
      my(cop=v/3^valuation(v,3));if(kronecker(delta,cop)<0,next);fv++;
      fordiv(G+v,u,if(u>{umax} && u<2*F && (G*u^2+H*u+G^2)%v==0,qv++;test(u,v)))
    )
  );
  print("VDONE ",nv," ",wheel," ",fv," ",qv," ",sol);
}};
runu();runv();print("COMPLETE ",sol);quit()
"""
out=root/f'exact-{umax}-{vmax}.gp'
out.write_text(src,encoding='utf8')
bits={i:('old' if b<=10000 or d<=100001 else 'u' if b<=umax else 'v' if d<=vmax else 'open') for i,(a,b,c,d) in enumerate(boxes)}
print('box coverage',dict(Counter(bits.values())), 'u bins',len(urows),'v bins',len(vrows), 'least inert primes',bad[:10],flush=True)
(root/f'coverage-{umax}-{vmax}.json').write_text(json.dumps(dict(u_max=umax,v_max=vmax,box_indices_by_status={s:[i for i,a in bits.items() if s==a] for s in ('old','u','v','open')})),encoding='utf8')
