"""One-for-one exchanges along augmenting paths of exact private residue hulls."""
from collections import defaultdict
from pathlib import Path
import json,sys
from exchange import HERE,ROOT,Universe,elig
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import coo_matrix

def read(f):return [tuple(map(int,s.split())) for s in f.read_text().splitlines()]

def main():
    src=[read(HERE/'thin-001.txt'),read(ROOT/'checked-half-no3-5040.txt')]
    ids=[];rr=[]
    for side,rows in enumerate(src):
        u=Universe(rows)
        for m,r in rows:
            h=u.exact_hull(m,m,r)
            if h is None:choices=[(m,r)]
            else:choices=[(d,h[1]%d) for d in elig(h[0])]
            assert (m,r) in choices
            rr.append(dict(side=side,m=m,hull=h,labels=choices))
        u.close()
    (HERE/'exchange-options.json').write_text(json.dumps(rr,separators=(',',':')),encoding='utf8')
    labels=sorted({d for v in rr for d,r in v['labels']})
    keys=[];cols=[];objective=[];metadata=[]
    for j,v in enumerate(rr):
        side=v['side']
        for d,r in v['labels']:
            keys.append((side,j,d,r));cols.append({('token',j):1,('side',side,d):1,('label',d):1})
            objective.append(.0000001*(d!=v['m']));metadata.append(0)
    overlap=set(m for m,a in src[0])&set(m for m,a in src[1])
    weighted='--weight' in sys.argv
    for d in labels:
        keys.append(None);cols.append({('label',d):-1})
        objective.append((1/d+.000001) if weighted else 1);metadata.append(d)
    cut=[]
    def solve():
        names={k for col in cols for k in col};lhs={k:(1 if k[0]=='token' else 0) for k in names}
        rhs={k:1 for k in names};rows={k:i for i,k in enumerate(names)}
        dat=[];row=[];col=[]
        for i,h in enumerate(cols):
            for k,a in h.items():row.append(rows[k]);dat.append(a);col.append(i)
        low=[lhs[k] for k in names];high=[rhs[k] for k in names]
        for c in cut:
            row.extend([len(low)]*len(c));dat.extend([1]*len(c));col.extend(c)
            low.append(1);high.append(len(c))
        A=coo_matrix((dat,(row,col)),shape=(len(low),len(keys))).tocsc()
        sol=milp(objective,integrality=np.ones(len(keys)),bounds=Bounds(0,1),constraints=LinearConstraint(A,low,high),
                 options={'time_limit':50,'threads':1,'mip_rel_gap':0})
        assert sol.x is not None
        sel=[i for i,v in enumerate(sol.x) if v>.5 and keys[i] is not None]
        return sel,sol.fun,sol.mip_dual_bound
    # To obtain an uncovered point, allow building the SAT complement before asserting completeness.
    from thin import Solver,IDPool,CardEnc,EncType
    from exchange import factor
    from math import lcm
    def uncovered(out):
        L=lcm(*(d for d,r in out));po=IDPool()
        with Solver(name='cadical195') as s:
            for p,e in factor(L):
                for j in range(e):
                    vs=[po.id((p,j,i)) for i in range(p)]
                    s.append_formula(CardEnc.equals(vs,1,vpool=po,encoding=EncType.seqcounter).clauses)
            for d,r in out:s.add_clause([-po.id((p,j,r//p**j%p)) for p,e in factor(d) for j in range(e)])
            if not s.solve():return None
            ys=set(s.get_model());x=0
            for p,e in factor(L):
                q=p**e;other=L//q
                val=sum(next(i for i in range(p) if po.id((p,j,i)) in ys)*p**j for j in range(e))
                x+=val*other*pow(other,-1,q)
            return x%L
    for it in range(300):
        sel,f,lower=solve()
        out=[[(keys[i][2],keys[i][3]) for i in sel if keys[i][0]==s] for s in (0,1)]
        holes=[uncovered(o) for o in out]
        if it%20==0:print('iterations',it,'assign',f,'invalid sides',sum(val is not None for val in holes),flush=True)
        if all(x is None for x in holes):
            used=[{d for d,r in side} for side in out]
            rem=sorted(used[0]&used[1])
            rec=dict(iteration=it,bound=lower,original_conflicts=len(overlap),classes=out,conflicts=rem)
            (HERE/('matched-weighted.json' if weighted else 'matched-hulls.json')).write_text(json.dumps(rec,separators=(',',':')),encoding='utf8')
            print('valid',len(rem),rem,flush=True);return
        for side,x in enumerate(holes):
            if x is not None:
                possible=[i for i,k in enumerate(keys) if k is not None and k[0]==side and x%k[2]==k[3]]
                assert possible and not set(possible).intersection(sel);cut.append(possible)
    print('limit',len(cut),flush=True)
if __name__=='__main__':main()
