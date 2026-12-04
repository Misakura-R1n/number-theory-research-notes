from pathlib import Path
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
T=list(combinations(range(16),3));P=list(combinations(range(16),2));pi={p:i for i,p in enumerate(P)}
A=np.zeros((560,120));S=np.zeros((16,120))
for k,t in enumerate(T):
    for p in combinations(t,2):A[k,pi[p]]=1
for i,p in enumerate(P):S[list(p),i]=1
table=Path('../../erdos500-17/level-16.txt').read_text().splitlines()
def calc(idx,colors):
    h=int(table[idx],16);b=np.array([h>>j&1 for j in range(560)],dtype=int)
    d=(S@A.T@b)/2
    rt=[j for j,t in enumerate(T) if b[j] and len(set(colors[i] for i in t))<3]
    m=linprog(np.ones(120),A_ub=csr_matrix(np.vstack([-A[rt],S])),b_ub=np.r_[-np.ones(len(rt)),d-57],
              bounds=[(0,2)]*120,method='highs')
    return None if m.status==2 else round(m.fun,3)
if __name__=='__main__':
    from random import Random
    from collections import Counter
    g=Random(931)
    for sizes in ((5,5,6),(4,5,7),(3,6,7),(3,3,10)):
        a=[]
        for i in range(40):
            c=[j for j,n in enumerate(sizes) for _ in range(n)];g.shuffle(c)
            a.append(calc(g.randrange(958),c))
        v=[x for x in a if x is not None];print(sizes,len(v),min(v or [0]),max(v or [0]),sum(x>=34.001 for x in v),len(a)-len(v))
