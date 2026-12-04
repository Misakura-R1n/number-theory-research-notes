"""Exact two-part isolation counts for deletions from balanced tripartite orgraphs."""
from functools import cache
from itertools import product
from math import comb
from multipartite500 import degree_floor, turan


@cache
def costs(a,b):
    # Left-justifying rows of lengths z_i maximizes the number of pairs in columns.
    # In decreasing row order that column contribution is sum i*z_i, zero-based.
    states={(b,0):0}
    for i in range(a):
        new={}
        for (last,k),score in states.items():
            for u in range(last+1):
                key=u,k+u
                new[key]=max(new.get(key,0),score+comb(u,2)+i*u)
        states=new
    return [k*(a+b-2)-max(v for (x,j),v in states.items() if j==k)
            for k in range(a*b+1)]


def run(n):
    a,b,c=n//3,(n+1)//3,(n+2)//3
    M=a*b+b*c+c*a
    inside=comb(a,3)+comb(b,3)+comb(c,3)
    blocks=[costs(a,b),costs(b,c),costs(c,a)]
    combined=[0]
    for group in blocks:
        expanded=[10**25]*(len(combined)+len(group)-1)
        for i,x in enumerate(combined):
            for j,y in enumerate(group):
                expanded[i+j]=min(expanded[i+j],x+y)
        combined=expanded
    values=[inside+degree_floor(M-k,n)+v-(comb(n,3)-turan(n)) for k,v in enumerate(combined)]
    return [(k,v) for k,v in enumerate(values) if v<0]


if __name__=='__main__':
    for n in range(1,33):
        print(n,run(n))
