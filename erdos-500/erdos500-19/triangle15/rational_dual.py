"""Search for exact positive linear combinations of the old-edge inequalities."""
from fractions import Fraction
from math import lcm
from collections import Counter
from pathlib import Path
import json,sys
from projection_lp import ip,trip,np,linprog,csr_matrix

def certify(source,goal):
    survivors=[];certificate=[];denominators=Counter()
    for s in source.read_text().splitlines():
        mask=int(s,16);sub=np.array([j for j in range(455) if mask>>j&1],dtype=int)
        A=trip[sub];cap=np.minimum(3,10-A.sum(axis=0))
        result=linprog(-np.ones(105),A_ub=csr_matrix(A),b_ub=np.full(len(sub),6),bounds=list(zip(np.zeros(105),cap)),method='highs')
        assert result.success
        if -result.fun>goal-1e-5:
            survivors.append(s);continue
        y=[(int(j),Fraction(float(-v)).limit_denominator(10000)) for j,v in zip(sub,result.ineqlin.marginals) if v < -1e-7]
        D=lcm(*(w.denominator for _,w in y))
        if D>10**10:
            D=1000000;y=[(j,Fraction(int(float(w)*D),D)) for j,w in y]
        z=[(j,int(D*w)) for j,w in y]
        coverage=[0]*105
        for j,w in z:
            for p in ip[j]:coverage[p]+=w
        total=6*sum(w for j,w in z)+sum(int(cap[p])*max(0,D-coverage[p]) for p in range(105))
        assert total<D*goal,(s,total,D,goal)
        denominators[D]+=1;certificate.append([s,D,z])
    print(source.name,goal,'strict',len(certificate),'survive',len(survivors),'denominators',denominators,flush=True)
    base=source.stem.removeprefix('weak-')
    Path('dual-'+base+'.json').write_text(json.dumps(certificate,separators=(',',':')))
    Path('dual-survivors-'+base+'.txt').write_text(''.join(s+'\n' for s in survivors))
if __name__=='__main__':
    for ne in map(int,sys.argv[1:]):certify(Path('weak-'+str(ne)+'.txt'),3*(61+273-ne))
