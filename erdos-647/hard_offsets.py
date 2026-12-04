from collections import Counter
from pathlib import Path
from math import isqrt
import json
import sys

from sympy import isprime
from affine import assess

P=Path(__file__).resolve().parent
J=[1,2,3,4,5,6,8,9,10,12,18,20,24]
SMALL=(2,3,5,7,11,13,17,19)


def hard_passes(n,j):
    m=n-j
    known=1
    for p in SMALL:
        if m%p:
            continue
        exponent=0
        while m%p==0:
            m//=p
            exponent+=1
        known*=exponent+1
    if m==1:return known<=j+2
    budget=(j+2)//known
    assert budget<=3
    if budget<2:return False
    if isprime(m):return True
    r=isqrt(m)
    return budget==3 and r*r==m and bool(isprime(r))


def run(path):
    counts=[0]*(len(J)+1)
    records=[]
    final=[]
    best=0
    for line in path.read_text().splitlines():
        n=int(line)
        counts[0]+=1
        for i,j in enumerate(J):
            if not hard_passes(n,j):break
            counts[i+1]+=1
            if i==len(J)-1:final.append(n)
            if i==9:
                # 1..6,8,9,10,12 passed. Factor the window in its natural order.
                tr=assess(n,220)
                d=len(tr)-int(tr[-1][1]>tr[-1][0]+2)
                if d>best:
                    best=d
                    records.append(dict(n=n,prefix=d,trace=tr))
    return dict(path=str(path),offsets=J,counts=counts,all_hard=final,best=best,records=records)


if __name__=="__main__":
    r=run(Path(sys.argv[1]))
    Path(sys.argv[2]).write_text(json.dumps(r),encoding="utf8")
    print(r['counts'],r['best'],r['all_hard'])
