import math, json
from check import B,L,RS,HERE,REF
from wheel import divisors
D=divisors(B);tau={d:len(divisors(d)) for d in D}
hard={1,2,3,4,5,6,8,9,10,12,18,20,24}
cap=math.isqrt(L-4*tau[B]-1)//65521
primes=[p for p in range(23,65522) if all(p%d for d in range(2,math.isqrt(p)+1))]
levels=[math.prod(p for p in primes if lo<=p<=hi) for lo,hi in ((23,541),(542,8191),(8192,65521))]
rows=[]
for r in RS:
    a=360360*r;js=[]
    for j in range(1,4*tau[B]-2):
        g=math.gcd(a-j,B)
        if g<=cap:d=g
        else:d=max((v for v in D if v<=cap and g%v==0),key=tau.get)
        if 4*tau[d]>j+2:js.append((j,d))
    assert hard<={j for j,d in js}
    extra=[j for j,d in js if j not in hard]
    ts=[int(t) for t in (REF/f'rough-{143*r}.txt').read_text().split()]
    survive=ts; counts=[]
    for primorial in levels:
        survive=[t for t in survive if all(math.gcd(primorial,a+B*t-j)==1 for j in extra)]
        counts.append(len(survive))
    rows.append(dict(r=r,shifts=js,input=len(ts),after_primes_23_541=counts[0],after_primes_23_8191=counts[1],after_primes_23_65521=counts[2]))
result=dict(rows=rows,before=sum(x['input'] for x in rows))
for level in (541,8191,65521):
    name=f'after_primes_23_{level}';result[name]=sum(x[name] for x in rows)
(HERE/'extended-profiles.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in result.items() if k!='rows'})
