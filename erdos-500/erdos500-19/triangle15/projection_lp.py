from itertools import combinations
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
P=list(combinations(range(15),2));ix={p:i for i,p in enumerate(P)};T=list(combinations(range(15),3))
ip=np.array([[ix[p] for p in combinations(t,2)] for t in T],dtype=int)
inc=np.zeros((15,105),dtype=int)
for j,(a,b) in enumerate(P):inc[a,j]=inc[b,j]=1
trip=np.zeros((455,105),dtype=int)
for j,(a,b,c) in enumerate(ip):trip[j,[a,b,c]]=1
# m_ij is the multiplicity of i,j across the three new link graphs.
# p_i=81-d_i - sum_j m_ij.  General constraint p_i+p_j+2m_ij<=9.
pw=np.array([-inc[a]-inc[b] for a,b in P]);pw[np.arange(105),np.arange(105)]+=2

def solve(mask,mode=0):
    bits=np.array([int(mask>>j&1) for j in range(455)],dtype=int)
    d=(inc@(trip.T@bits))//2;c=trip.T@bits
    lo=np.zeros(15,dtype=int);hi=np.minimum(3,d-51)
    if mode:
        # If every J triangle is missing, p=1,2 forces at least one
        # nonzero cross deficit, while p=3 forces at least two.
        hi=np.array([max(p for p,mind in enumerate((51,53,54,56)) if v>=mind) for v in d])
    lowD=81-d-hi;hiD=81-d-lo
    mcap=np.minimum(3,10-c)
    upper=np.full(455,6,dtype=int)
    if mode:upper=np.minimum(upper,29-trip@c)
    A=np.r_[trip[bits==1],inc,-inc,pw]
    b=np.r_[upper[bits==1],hiD,-lowD,np.array([9-(81-d[a])-(81-d[b]) for a,b in P])]
    res=linprog(np.zeros(105),A_ub=csr_matrix(A),b_ub=b,A_eq=np.ones((1,105)),b_eq=[183],bounds=list(zip(np.zeros(105),mcap)),method='highs')
    assert res.status in (0,2),res.message
    return res.success
if __name__=='__main__':
    counts=Counter()
    with Path('lp-273.txt').open('w') as out:
        for s in Path('triangle-273.txt').read_text().splitlines():
            if not solve(int(s,16)):counts['base_unsat']+=1;continue
            if not solve(int(s,16),1):counts['missing_unsat']+=1;continue
            out.write(s+'\n');counts['survive']+=1
    print(counts)
