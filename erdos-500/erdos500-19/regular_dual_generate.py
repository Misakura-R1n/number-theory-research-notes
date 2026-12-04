"""Find short rational witnesses for the distance-distribution relaxation."""

from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog


def find_dual(s, mode, infinite=False, cut=F(1,16),odd=False):
    eta = F(1,50) if infinite else F(0)
    if infinite:
        cut=F(1,10)
    scale = s+.5 if odd else s
    mean = (1-1/(2*s+1)**2)/2 if odd else .5
    if odd:cut=F(0)
    x = np.arange(1, s+1)/scale
    hi = x >= float(1-eta)-1e-13
    if infinite:
        x=np.r_[x,float(1-eta)];hi=np.r_[hi,False]
    kx=hi.astype(float)*(1 if mode=='small' else float(cut-4*eta))
    ky=hi.astype(float)*(0 if mode=='small' else float(cut-4*eta))
    hm=np.outer(hi,hi) if mode=='large' else np.zeros((len(x),len(x)),dtype=bool)
    tx=np.array([np.ones_like(x),x,(1-2*x)**3])/x**2
    target=2/np.maximum.outer(x,x)
    kx=kx/x**2;ky=ky/x**2
    cap=[1,mean,0,1,mean,0,-float(cut) if mode=='small' else 0]
    rows=[[1,0,1,0,0,0,0],[0,0,0,1,0,1,0]];bounds=[0,0]

    def add(i,j):
        rows.append([*tx[:,i],*tx[:,j],-kx[i]-ky[j]+float(hm[i,j])]);bounds.append(target[i,j])

    for i in [0,s//2-1,s-1]:
        for j in [0,s//2-1,s-1]:add(i,j)
    lim=2
    for attempt in range(300):
        res=linprog(-np.asarray(cap),A_ub=rows,b_ub=bounds,bounds=[(-lim,lim),(-10,10),(0,lim)]*2+[(0,lim)])
        assert res.success,res.message
        v=res.x;a=v[:3]@tx-v[6]*kx;b=v[3:6]@tx-v[6]*ky
        error=a[:,None]+b[None,:]+v[6]*hm-target
        i,j=np.unravel_index(error.argmax(),error.shape)
        if error[i,j]<3e-8:break
        for ii in [i]:
            add(ii,error[ii,:].argmax())
        for jj in [j]:
            add(error[:,jj].argmax(),jj)
    else:raise ValueError('no convergence')
    v=[F(float(t)).limit_denominator(10**8) for t in v]
    safety=F(1,200000) if infinite else F(1,10**8)
    v[0]-=safety;v[3]-=safety
    obj=v[0]+v[3]+(v[1]+v[4])*F(mean).limit_denominator(10**8)-(v[6]*cut if mode=='small' else 0)
    return list(map(str,v)),float(obj)


if __name__=='__main__':
    import sys
    if sys.argv[1]=='continuous':
        out={m:find_dual(600,m,True)[0] for m in ['small','large']}
        print(out)
        Path('regular-dual-continuous.json').write_text(json.dumps(out))
    elif sys.argv[1]=='odd':
        result={}
        for lower in range(1,int(sys.argv[2])+1):
            N=2*lower+1;scale=F(N,2)
            data,bound=find_dual(lower,'small',odd=True)
            result[str(N)]=data
            D=N*lower*(N-lower)-N*(N*N-1)//6
            if bound*float(scale)**3<=D-1:print('weak odd',N,bound*float(scale)**3,D,flush=True)
        Path('regular-dual-odd.json').write_text(json.dumps(result))
    else:
        result={}
        for s in range(3,int(sys.argv[1])+1):
            pairs={m:find_dual(s,m) for m in ['small','large']}
            result[str(s)]={m:p[0] for m,p in pairs.items()}
            bound=min(p[1] for p in pairs.values())
            target=(2*s**3+s)//3
            if bound*s**3<=target-1:print('weak',s,bound*s**3,target,flush=True)
        Path('regular-dual-finite.json').write_text(json.dumps(result))
