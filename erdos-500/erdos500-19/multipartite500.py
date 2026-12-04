"""Finite-size bounds for complete multipartite Fon-der-Flaass orgraphs."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
import json


def parts(n,cap=None):
    if n==0:
        yield ()
        return
    for x in range(min(n,cap or n),0,-1):
        for rest in parts(n-x,x):
            yield (x,)+rest


def turan(n):
    a,b,c=n//3,(n+1)//3,(n+2)//3
    return a*b*c+comb(a,2)*b+comb(b,2)*c+comb(c,2)*a


def degree_floor(total,n):
    d,r=divmod(total,n)
    return (n-r)*comb(d,2)+r*comb(d+1,2)


@cache
def best_chain(a,b,k,t,scale):
    # Degrees use original vertices, with at most k supplementary outneighbors.
    # A chain word read from left to right can have either class first.
    def cost(j,rest):
        x=max(j,min(j+rest,(t+scale-1)//scale))
        return scale*comb(x,2)-t*x
    A=[cost(j,k) for j in range(b+1)]
    B=[cost(i,k) for i in range(a+1)]
    dp=[j*B[0] for j in range(b+1)]
    for i in range(1,a+1):
        dp[0]+=A[0]
        for j in range(1,b+1):
            dp[j]=min(dp[j]+A[j],dp[j-1]+B[i])
    return dp[-1]


def bound(w):
    n=sum(w)
    T=turan(n)
    M=(n*n-sum(x*x for x in w))//2
    I=sum(comb(x,3) for x in w)
    target=comb(n,3)-T-1-I
    if degree_floor(M,n)>target:return 'convex',None
    if len(w)<2:return 'single',None
    a,b=w[:2];k=n-a-b
    for den in (1,2):
        for t in sorted(range(den*n+1),key=lambda t:abs(t*n-den*M)):
            if den>1 and t%den==0:continue
            h=(t+den-1)//den
            tail=sum(c*(den*comb(min(h,n-c),2)-t*min(h,n-c)) for c in w[2:])
            value=t*M+best_chain(a,b,k,t,den)+tail
            if value>den*target:
                return 'chain',[t,den,value,target]
    if 54*(2*T+2+M)>10*n**3:return 'asymptotic',None
    return 'open',None


def run(n):
    counts=Counter(); left=[];certificate=[]
    for w in parts(n):
        result,cert=bound(w)
        counts[result]+=1
        if result=='open':left.append(w)
        if result=='chain':certificate.append((w,cert))
    print(n,dict(counts),'remaining',left,flush=True)
    return dict(n=n,counts=dict(counts),remaining=left,chains=certificate)


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('orders',nargs='+',type=int);p.add_argument('--out',type=Path)
    a=p.parse_args();results=[run(n) for n in a.orders]
    if a.out:a.out.write_text(json.dumps(results))
