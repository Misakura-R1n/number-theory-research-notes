"""Expand the recorded winning quotient at each order and check every link triangle."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import sys


def partition_count(n,k):
    dp=[1]+[0]*(n-k)
    for i in range(1,k+1):
        for j in range(i,n-k+1):dp[j]+=dp[j-i]
    return dp[-1]


def check(line):
    k,n,parts,maximum,target,ties,code,mask,*w=map(int,line.split())
    assert sum(w)==n and len(w)==k and w==sorted(w,reverse=True)
    assert 1<=ties<=parts==partition_count(n,k)
    subsets=list(combinations(range(k),3))
    chosen={triple for j,triple in enumerate(subsets) if (mask>>j)&1}
    arcs=set()
    for a,b in combinations(range(k),2):
        code,digit=divmod(code,3)
        if digit:arcs.add((a,b) if digit==1 else (b,a))
    assert code==0
    sinks=set(range(k))-{a for a,b in arcs}
    types=[i for i,size in enumerate(w) for _ in range(size)]
    # The three nearly equal subclasses reproduce the registered cyclic lower bound.
    subclasses=[]
    for m in w:
        subclasses+=sum(([b]*((m+b)//3) for b in range(3)),[])
    pair_links=[[0]*n for _ in range(n)]
    count=0
    for i,j,l in combinations(range(n),3):
        a,b,c=types[i],types[j],types[l]
        if a==b==c:
            xs=(subclasses[i],subclasses[j],subclasses[l]); cnt=Counter(xs)
            hit=a in sinks and (len(cnt)==3 or any(v==2 and (u+1)%3 in cnt for u,v in cnt.items()))
        elif a==b:hit=(a,c) in arcs
        elif b==c:hit=(b,a) in arcs
        else:hit=(a,b,c) in chosen
        if hit:
            count+=1;pair_links[i][j]|=1<<l;pair_links[i][l]|=1<<j;pair_links[j][l]|=1<<i
    assert count==maximum
    for a,b in combinations(range(n),2):
        nb=pair_links[a][b]
        later=nb>>(b+1)
        while later:
            bit=later&-later
            c=b+bit.bit_length()
            assert not (nb&pair_links[a][c]&pair_links[b][c])>>(c+1)
            later-=bit
    a,b,c=n//3,(n+1)//3,(n+2)//3
    assert target==a*b*c+comb(a,2)*b+comb(b,2)*c+comb(c,2)*a
    return n,count


if __name__=='__main__':
    for file in map(Path,sys.argv[1:]):
        orders=[check(line) for line in file.read_text().splitlines()]
        print(file.name,len(orders),'expanded maxima checked',orders[0],orders[-1],flush=True)
