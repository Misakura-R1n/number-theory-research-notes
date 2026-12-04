"""Separate the contributions of zero, one, two, and at least three new primes."""
from argparse import ArgumentParser
from fractions import Fraction
from heapq import nlargest
from math import comb,prod,gcd
from pathlib import Path
import json
from support_budget273 import prime_sieve


def compute(V,Q,kmax,source,out):
    unit=10**15
    base=[2,3,5,7,11,13,17]
    W=Fraction(3)*prod(Fraction(p,p-1) for p in base[1:])
    ban={int(s.split()[0]) for s in source.read_text().splitlines()}
    tab=prime_sieve(2*V+1);extras=[p for p in range(19,Q+1) if tab[p]]
    smooth=[1]
    def visit(x,i):
        for j in range(i,len(base)):
            y=x*base[j]
            if y>V:break
            smooth.append(y);visit(y,j)
    visit(1,0);smooth.sort()
    def down_bad(t):
        total=0
        for s in smooth:
            m=s*t
            if m>V:break
            if m<3 or m in ban or not tab[2*m+1]:total+=(unit*(1+(m%2==0)))//m
        return total
    def ceil_raw(d):
        return (unit*W.numerator+W.denominator*d-1)//(W.denominator*d)
    zero=ceil_raw(1)-down_bad(1)
    # The moduli q and 2q induce classes modulo q on the surviving parity.
    # Distinct q-coordinates are independent, so their union loses at least
    # e2(w)-e3(w) >= (1-sum(w)/3)*e2(w), with w_q=h_q/q.
    kappa=max(Fraction(),1-Fraction(2,3)*sum(Fraction(1,p) for p in extras[:kmax]))
    primeonly={q:int(q not in ban and tab[2*q+1])+int(2*q not in ban and tab[4*q+1]) for q in extras}
    single=[];pairs=[];incident=[[] for _ in extras]
    for i,q in enumerate(extras):
        t=q;excluded=0
        while t<=V:excluded+=down_bad(t);t*=q
        # The base-only family is independent of all these q-only classes.
        # Its density <= zero/unit, so together they occupy at most
        # b+(1-b)*(1-product(1-w)), evaluated at b=zero/unit.
        single.append(ceil_raw(q-1)-excluded-(zero*primeonly[q])//q)
        for j,r in enumerate(extras[:i]):
            excluded=0; t=q
            while t*r<=V:
                u=t*r
                while u<=V:excluded+=down_bad(u);u*=r
                t*=q
            overlap=((unit-zero)*kappa.numerator*primeonly[q]*primeonly[r])//(kappa.denominator*q*r)
            v=ceil_raw((q-1)*(r-1))-excluded-overlap
            pairs.append(v);incident[i].append(v);incident[j].append(v)
    # For >=3 distinct new primes, a value 2*m+1 equal to a wheel prime is impossible.
    wheel=3*5*7*11
    wheelweights=[0]*wheel
    for m in smooth:wheelweights[m%wheel]+=unit*(1+(m%2==0))//m
    excluded=min(sum(w for t,w in enumerate(wheelweights) if gcd(2*t*v+1,wheel)>1)
                 for v in range(wheel) if gcd(v,wheel)==1)
    large_factor=W-Fraction(excluded,unit)
    # A virtual vertex for each unseen prime, bounded using q>Q.
    for i,q in enumerate(extras):
        incident[i].extend([ceil_raw((q-1)*Q)]*(kmax-1))
    extra_star=[ceil_raw((p-1)*Q) for p in extras]+[ceil_raw(Q*Q)]*(kmax-1)
    stars=[nlargest(kmax-1,es) for es in incident]
    unseen_star=nlargest(kmax-1,extra_star)
    single+=kmax*[ceil_raw(Q)]
    pairs+=comb(kmax,2)*[ceil_raw(18*Q)]
    top1=nlargest(kmax,single);top2=nlargest(comb(kmax,2),pairs)
    records=[]
    for k in range(kmax+1):
        # All elementary symmetric functions with nonnegative coefficients
        # increase as we replace primes by the first k outside-base primes.
        weights=[Fraction(1,p-1) for p in extras[:k]]
        high=prod(1+t for t in weights)-1-sum(weights)-sum(
            u*v for i,u in enumerate(weights) for v in weights[:i])
        values=[2*single[j]+sum(stars[j][:max(0,k-1)]) for j in range(len(extras))]
        values += [2*ceil_raw(Q)+sum(unseen_star[:max(0,k-1)])]*k
        shared=Fraction(sum(nlargest(k,values)),2)
        low=min(shared,sum(top1[:k])+sum(top2[:comb(k,2)]))
        bound=(Fraction(zero)+low)/unit+large_factor*high
        records.append(dict(k=k,numerator=bound.numerator,denominator=bound.denominator))
        print(k,round(float(bound),9),flush=True)
    out.write_text(json.dumps(dict(cutoff=V,prime_bound=Q,unit=unit,source=str(source),
                                   zero=zero,top_singles=top1,top_pairs=top2,wheel=wheel,
                                   overlap_coefficient=str(kappa),wheel_loss=excluded,results=records),indent=2))


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--cutoff',type=int,default=2000000)
    p.add_argument('--prime',type=int,default=5000);p.add_argument('--kmax',type=int,default=20)
    p.add_argument('--source',type=Path,default=Path('private-no2-nine.txt'))
    p.add_argument('--out',type=Path,default=Path('coord-support-interactions.json'))
    a=p.parse_args();compute(a.cutoff,a.prime,a.kmax,a.source,a.out)
