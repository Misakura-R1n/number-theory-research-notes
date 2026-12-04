from pathlib import Path
from math import prod,gcd,isqrt
from itertools import islice
from bisect import bisect_left,bisect_right
from collections import Counter
import json,hashlib
root=Path(__file__).resolve().parent
f=root/'source-tails/mixed-pair-bases.txt'
tab=[n for n in range(3,895,2) if all(n%i for i in range(3,isqrt(n)+1,2))]
counts=Counter();hits=[]
for line in f.open():
    size,*t=map(int,line.split());s=t[:size];lo,hi=t[size:]
    assert hi<=894
    k=size+2;A=prod(s);B=2*prod(p-1 for p in s);g=B-A
    counts['bases']+=1
    for q in tab[bisect_left(tab,lo):bisect_right(tab,hi)]:
        if q in s:continue
        counts['first_primes']+=1
        a=A*q;b=B*(q-1);c=b-a
        assert c>0
        N=(k+min(q,s[0])-2)//2
        rem=b%c
        for d in range(rem,N+1,c):
            if not d%2:continue
            r=(b-d)//c
            if r<=q or r in s:continue
            assert a*r-b*(r-1)==d
            counts['integer_pairs']+=1
            hits.append(dict(s=s,q=q,r=r,D=d,rank=k))
report=dict(counts=counts,hits=hits,input_sha256=hashlib.file_digest(f.open('rb'),'sha256').hexdigest())
(root/'source-tails/mixed-pair-results.json').write_text(json.dumps(report,indent=2))
print(counts,hits[:5])
