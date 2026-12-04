"""An exact bound uniform in the sizes and exponents of new period primes."""
from argparse import ArgumentParser
from fractions import Fraction
from math import prod
from pathlib import Path
import json


def prime_sieve(n):
    from math import isqrt
    s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=b'\0'*((n-p*p)//p+1)
    return s


def test(V,P,kmax,source,out):
    unit=10**15
    occupied={int(s.split()[0]) for s in source.read_text().splitlines()}
    assert 2 not in occupied
    table=prime_sieve(2*V+1)
    base=[2,3,5,7,11,13,17]
    extra=[i for i in range(18,P+1) if table[i]]
    big=[i for i in range(P+1,len(table)) if table[i]][:kmax]
    primes=base+extra
    buckets=[0]*(1<<len(extra))
    def visit(m,mask,i):
        if m<3 or m in occupied or not table[2*m+1]:
            buckets[mask]+=unit*(1+(m%2==0))//m
        for j in range(i,len(primes)):
            n=m*primes[j]
            if n>V:break
            visit(n,mask if j<len(base) else mask|1<<(j-len(base)),j)
    visit(1,0,0)
    # Ineligible small integers whose outside-base prime set lies inside a mask.
    for i in range(len(extra)):
        bit=1<<i
        for j in range(0,len(buckets),bit*2):
            for off in range(bit):buckets[j+bit+off]+=buckets[j+off]
    allw=[Fraction(3)*prod(Fraction(p,p-1) for p in base if p!=2)]
    for p in extra:allw.extend(v*Fraction(p,p-1) for v in allw[:])
    enlarge=[Fraction(1)]
    for q in big:enlarge.append(enlarge[-1]*Fraction(q,q-1))
    best=[None]*(kmax+1);arg=[None]*(kmax+1)
    for mask,w in enumerate(allw):
        c=mask.bit_count()
        bad=Fraction(buckets[mask],unit)
        for k in range(c,kmax+1):
            bound=w*enlarge[k-c]-bad
            if best[k] is None or bound>best[k]:
                best[k]=bound;arg[k]=[p for j,p in enumerate(extra) if mask>>j&1]
    rec=dict(cutoff=V,small_primes=P,unit=unit,source=str(source),results=[
        dict(k=k,numerator=v.numerator,denominator=v.denominator,
             maximizing_small=arg[k]) for k,v in enumerate(best)])
    out.write_text(json.dumps(rec,indent=2))
    for k,v in enumerate(best):print(k,round(float(v),8),arg[k],flush=True)


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--cutoff',type=int,default=1000000)
    p.add_argument('--prime',type=int,default=73);p.add_argument('--kmax',type=int,default=9)
    p.add_argument('--source',type=Path,default=Path('private-no2-nine.txt'))
    p.add_argument('--out',type=Path,default=Path('coord-support-budget.json'))
    a=p.parse_args();test(a.cutoff,a.prime,a.kmax,a.source,a.out)
