"""Cover with terminal moduli allowed to divide each leaf's progression modulus."""
import argparse,json,time
from math import gcd,lcm
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from sympy import divisors,isprime
from cover273 import templates


def solve(L,T,banned,seconds):
    nodes=list(divisors(L)); A=[m for m in nodes if m>1 and m not in banned and isprime(2*m+1)]
    idx={d:i for i,d in enumerate(nodes)}; res={m:i+len(nodes) for i,m in enumerate(A)}
    cap={d:sum(gcd(d,m)/m for m in A) for d in nodes}
    reachable=set(); variables=[];upper=[];row=[];col=[];val=[]
    def var(d,m,recipe,ub,entries):
        j=len(variables); variables.append((d,m,recipe));upper.append(ub)
        for r,v in entries:row.append(r);col.append(j);val.append(v)
    for d in reversed(nodes):
        for m in A:
            if d%m ==0:
                var(d,m,None,1,[(idx[d],1),(res[m],1)]);reachable.add(d)
        for key,recipe in T.items():
            if all(d*k in reachable and mult<=int(cap[d*k]+1e-7) for k,mult in key):
                var(d,None,recipe,int(cap[d]+1e-7),[(idx[d],1)]+[(idx[d*k],-mult) for k,mult in key]);reachable.add(d)
    if 1 not in reachable:return {'L':L,'status':'no root'}
    M=coo_matrix((val,(row,col)),shape=(len(nodes)+len(A),len(variables))).tocsc()
    lo=np.zeros(M.shape[0]);lo[0]=1;hi=lo.copy();hi[len(nodes):]=1
    s=milp(np.array([1.0+(1/m if m else 0.) for d,m,r in variables]),
           bounds=Bounds(np.zeros(len(upper)),upper),integrality=np.ones(len(upper)),
           constraints=LinearConstraint(M,lo,hi),options={'time_limit':seconds,'threads':1})
    ans=dict(L=L,status=s.message,variables=len(variables))
    if s.x is None:return ans
    n=np.rint(s.x).astype(int)
    assert all(M@n<=hi) and all(M@n>=lo)
    pending={1:[0]};leaves=[]
    for j in sorted(range(len(n)),key=lambda j:variables[j][0]):
        d,m,r=variables[j]
        for _ in range(n[j]):
            a=pending[d].pop()
            if m:leaves.append((m,a%m))
            else:
                for k,z in r:pending.setdefault(d*k,[]).append(a+d*z)
    assert not any(pending.values()) and len(dict(leaves))==len(leaves)
    assert all(any(x%m==a for m,a in leaves) for x in range(L))
    return ans|dict(cover=sorted(leaves))

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('L',type=int,nargs='+');a.add_argument('--time',type=float,default=12);a.add_argument('--ban',type=int,nargs='*',default=[2])
    o=a.parse_args();T=templates(10)
    for L in o.L:print(json.dumps(solve(L,T,set(o.ban),o.time)),flush=True)
