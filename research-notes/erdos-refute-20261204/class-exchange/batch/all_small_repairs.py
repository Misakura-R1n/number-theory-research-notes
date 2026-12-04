"""Bound transfers for bounded total system size using the irredundant-cover dimension."""
from transfer_bound import *
from sympy import isprime,primerange,factorint
@lru_cache(None)
def factors(q):return list(factorint(q).items())
def possible(n):
    primes=list(primerange(2,n+1));qs=[]
    def rec(start,q,left):
        qs.append(q)
        for j in range(start,len(primes)):
            p=primes[j]
            if p-1>left:break
            rec(j,q*p,left+1-p)
    rec(0,1,n-1)
    avail=sorted((q,m) for q in qs if q>1 for m in ((q,2*q) if q%2 else (2*q,)) if isprime(2*m+1))
    rounds=[]
    while True:
        bad=[(q,m) for q,m in avail if any(sum(h%(p**e)==0 for h,a in avail)<p for p,e in factors(q))]
        if not bad:return avail,rounds
        gone=set(bad);rounds.append(bad);avail=[v for v in avail if v not in gone]
def main():
    donors={m for q,m in pool_of(ROOT/'witness-half-no2.txt')}
    results=[]
    for n in range(9,24):
        avail,rounds=possible(n)
        fresh=[m for q,m in avail if m not in donors]
        bound=n-len(fresh)
        if n<=10:bound=9
        results.append(dict(total=n,pool=len(avail),fresh=fresh,old_needed=bound))
        print(n,len(avail),len(fresh),bound)
    (HERE/'essential-transfer-counts.json').write_text(json.dumps(results,indent=2),encoding='ascii')
if __name__=='__main__':main()
