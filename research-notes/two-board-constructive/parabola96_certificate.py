"""Integer coefficient certificate for independently chosen label pairs."""
from collections import defaultdict
from itertools import combinations_with_replacement


def add(*terms):
    out=defaultdict(int)
    for scale,p in terms:
        for e,c in p.items():out[e]+=scale*c
    return {e:c for e,c in out.items() if c}


def multiply(*polynomials):
    p={(0,)*5:1}
    for q in polynomials:
        out=defaultdict(int)
        for e,c in p.items():
            for f,d in q.items():
                out[tuple(x+y for x,y in zip(e,f))]+=c*d
        p=out
    return p


def certify():
    V=[(6,6,0,0),(6,3,3,0),(6,2,2,2),(4,4,4,0),(3,3,3,3)]
    basis=[tuple(int(i==j) for i in range(5)) for j in range(5)]
    s=dict.fromkeys(basis,1);uu=multiply(s,s)
    A=[];B=[]
    for j in range(4):
        t=dict(zip(basis,(v[j] for v in V)));st=multiply(s,t);tt=multiply(t,t)
        A.append(add((72,uu),(-12,st),(1,tt)))
        B.append(add((12,st),(-2,tt)))
    diff=add((4,multiply(*A)),(-72**4,multiply(*([s]*8))),
             *((2,multiply(B[j],*(A[i] for i in range(4) if i!=j))) for j in range(4)))
    assert len(diff)==494 and all(c>0 for c in diff.values()) and (8,0,0,0,0) not in diff
    print('positive degree-eight coefficients:',len(diff),'smallest:',min(diff.values()),'largest:',max(diff.values()))


if __name__=='__main__':certify()
