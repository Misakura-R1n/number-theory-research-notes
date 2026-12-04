"""Assign disjoint rectangles grouped by u to an exact direct, trace or divisor search."""
from collections import defaultdict,Counter
import math,json
from geometry import root,F,A,G,T,unite

def run():
    rows=json.loads((root/'boxes-5.json').read_text())
    events=defaultdict(list)
    for i,(a,b,c,d) in enumerate(rows):
        events[a].append((1,i));events[b+1].append((0,i))
    active=set(); last=0; segments=[]; factors=[]
    cost=Counter()
    for x in sorted(events):
        if active:
            a,b=last,x-1
            slopes=[]; csum=0
            for i in sorted(active):
                c,d=rows[i][2:]
                w=d-c+1
                th=T(b); vmax=max(c,min(d,math.isqrt(th)))
                c_direct=(1+w/a)*0.10*8.5e-9
                c_trace=(2+(vmax-c+1)*max(0,th-c*vmax)/(2*a*a*c*vmax))*4.e-9
                # Avoid u64 overflow for extreme traces, including intermediates in computing qr.
                ceiling=(2*F*(F+b-1)+c+th//c)//a+1
                if ceiling>= 2**51: c_trace=float('inf')
                op,work=min([('wheel',c_direct),('trace',c_trace)],key=lambda q:q[1])
                slopes.append((i,op,work));csum+=work
            if csum>0.0062:
                op='factor'
                factors.append((a,b))
                cost[op]+=(b-a+1)*.031*.0062
                segments.append([a,b,[['factor',i] for i in sorted(active)]])
            else:
                segments.append([a,b,[[op,i] for i,op,w in slopes]])
                for i,op,w in slopes:cost[op]+=(b-a+1)*.031*w
        for what,i in events[x]:
            if what:active.add(i)
            else:active.remove(i)
        last=x
    factors=unite(factors)
    for kind in ['wheel','trace']:
        with (root/(kind+'.txt')).open('w',encoding='ascii') as f:
            for a,b,files in segments:
                ids=[i for op,i in files if op==kind]
                if ids:
                    print(a,b,len(ids),file=f)
                    for i in ids:
                        print(i,*rows[i][2:],file=f)
    (root/'route.json').write_text(json.dumps(dict(segments=segments,factor_ranges=factors,estimated_cpu_seconds=cost),separators=(',',':')))
    print('64-bit direct and trace ranges, factor projection:',len(segments),sum(b-a+1 for a,b in factors),cost,flush=True)
    with (root/'factor.gp').open('w',encoding='ascii') as f:
        print('default(factor_proven,1); F='+str(F)+';A=F-1;G=F*A;rows='+str([list(r) for r in factors])+';',file=f)
        print('''go()=
{
 my(np=0,nf=0,nv=0,ni=0,ns=0);
 for(i=1,#rows,
   my(a=rows[i][1],b=rows[i][2]);
   forprime(p=F+a,F+b,
     np++;if(gcd(A*p,F*(p-1))!=1,next);
     my(u=p-F,t=G*p*(p-1)-u);nf++;
     fordiv(t,v,
       if((G+v)%u,next);
       my(q=F+(G+v)/u);if(q<=p || !isprime(q),next);
       nv++;if((A*p*q-1)%v,next);
       my(r=1+(A*p*q-1)/v);if(r<=q,next);
       ni++;if(!isprime(r),next);
       if(A*p*q*r-F*(p-1)*(q-1)*(r-1)!=1,error("equation"));
       ns++;print("SOLUTION ",p," ",q," ",r);
     );
   );
   print("ROW ",i," ",nf," ",ns);
 );
 print("COMPLETE ",np," ",nf," ",nv," ",ni," ",ns);
};
go();quit()''',file=f)
if __name__=='__main__':run()
