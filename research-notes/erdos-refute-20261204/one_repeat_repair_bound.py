"""Count distinct fresh classes needed to cover 2 mod 4 with the odd side fixed."""
from fractions import Fraction
from math import gcd,prod
from pathlib import Path
import json
import sys
from check_lift273 import prime


base=Path(__file__).resolve().parent
tag='-thinned' if '--thinned' in sys.argv else ''
source='one-repeat-thinned.txt' if tag else 'one-repeat-original.txt'
used={int(s.split()[0]) for s in (base/source).read_text().splitlines()}
limit=4000
groups=[]
products=[]
surviving=[]
gains=[]
plain=[]
for q in range(2,limit+1):
    for d in (2*q,4*q):
        if d//gcd(d,4)!=q or d in used or not prime(d+1):
            continue
        options=[i for i,den in enumerate(products) if gcd(den,q)==1]
        if options:
            i=min(options,key=surviving.__getitem__)
        else:
            i=len(groups)
            groups.append([])
            products.append(1)
            surviving.append(Fraction(1))
        gains.append((surviving[i]/q,i,q,d))
        plain.append(Fraction(1,q))
        groups[i].append((q,d))
        products[i]*=q
        surviving[i]*=Fraction(q-1,q)


def first_possible(values):
    total=Fraction(0)
    for k,v in enumerate(sorted(values,reverse=True),1):
        previous=total
        total+=v
        if total>=1:
            # Each unlisted modulus has q>limit, hence cannot improve this prefix.
            assert v>=Fraction(1,limit+1)
            return k,previous,total
    raise ValueError('Increase the truncation')


k,previous,total=first_possible(g for g,i,q,d in gains)
k0,_,_=first_possible(plain)
record=dict(minimum_fresh_classes=k,plain_minimum=k0,limit=limit,
            upper_for_one_less=str(previous),next_bound=str(total),groups=groups)
(base/f'one-repeat-repair-bound{tag}.json').write_text(json.dumps(record))
print('plain lower bound',k0,'CRT lower bound',k,'maximum mass at',k-1,'=',float(previous))
