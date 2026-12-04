"""Enumerate complete small radicals directly, without Euler or congruence prefix pruning."""
from math import isqrt,prod
from pathlib import Path
import json
odd=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
def replay(k,X):
    limit=X//prod(odd[:k-1]);p=bytearray(b'\1')*(limit+1)
    p[:2]=b'\0\0'
    for i in range(2,isqrt(limit)+1):
        if p[i]:p[i*i::i]=bytes((limit-i*i)//i+1)
    primes=[i for i in range(3,limit+1,2) if p[i]]
    rows=[];total=0
    def visit(start,t,R,phi,S):
        nonlocal total
        for i in range(start,len(primes)-t+1):
            L=primes[i:i+t]
            if R*prod(L)>X:break
            q=L[0]
            if t==1:
                total+=1;r=R*q;D=r-2*phi*(q-1)
                if 0<D and 2*D+1<k+S[0]:rows.append([*S,q])
            else:visit(i+1,t-1,R*q,phi*(q-1),S+[q])
    visit(0,k,1,1,[])
    return dict(k=k,X=X,all_full_radicals=total,positive_small_defect=rows)
runs=[replay(9,10**12),replay(10,10**12)]
assert all(r['all_full_radicals']>0 and not r['positive_small_defect'] for r in runs)
out=dict(exhaustive=runs,odd_primorials={i:prod(odd[:i]) for i in range(14,20)})
print(out)
Path(__file__).with_name('brute-height.json').write_text(json.dumps(out,indent=2)+'\n')
