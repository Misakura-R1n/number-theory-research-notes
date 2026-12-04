from pathlib import Path
from itertools import combinations
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
P=list(combinations(range(17),2));T=list(combinations(range(17),3))
pi={p:i for i,p in enumerate(P)}
A=np.zeros((680,136),dtype=int)
for j,t in enumerate(T):
    for p in combinations(t,2):A[j,pi[p]]=1
inc=np.array([[int(v in p) for p in P] for v in range(17)])
def calc(mask,R,phase=0):
    old=[j for j in range(680) if mask>>j&1]; rows=A[old]
    R=set(R);r=len(R)
    cap=np.array([1 if a in R and b in R else 2 for a,b in P])
    d=(inc@rows.sum(axis=0))//2
    # Ordinary sum of m constraints, with d_H(x)>=89.
    extra=[];rhs=[]
    if phase:
        ed=set(T[i] for i in old);outside=set(range(17))-R
        for x in outside:
            nbs={tuple(sorted(p)) for p in combinations(R,2) if tuple(sorted((*p,x))) in ed}
            for size in (3,4,5,6):
                for K in combinations(sorted(R),size):
                    pairs=list(combinations(K,2))
                    if any(p not in nbs for p in pairs):continue
                    row=np.zeros(136);row[[pi[tuple(sorted((x,i)))] for i in K]+[pi[p] for p in pairs]]=1
                    extra.append(row);rhs.append(size+len(pairs)+1)
    mat=np.vstack([rows,-inc]+([extra] if extra else []))
    b=np.r_[np.full(len(old),4),[int(v in R)+d[v]-89 for v in range(17)],rhs]
    p=linprog(-np.ones(136),A_ub=csr_matrix(mat),b_ub=b,bounds=list(zip(np.zeros(136),cap)),method='highs')
    return None if p.status==2 else round(-p.fun,4)
if __name__=='__main__':
    from random import Random
    f=Path('../high16-seeds/level-17-high16.txt').read_text().splitlines()
    r=Random(8)
    for size in (13,14,15):
        ans=Counter()
        for i in range(50):
            h=int(r.choice(f),16);R=r.sample(range(17),size);v=calc(h,R,1)
            ans[v]=ans[v]+1
        print(size,ans,flush=True)
