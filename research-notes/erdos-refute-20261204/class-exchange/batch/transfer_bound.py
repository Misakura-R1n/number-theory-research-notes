"""Sharp coverage of 2 mod 4 using up to k transferred old labels; lower bounds for fresh labels."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,lcm
from itertools import combinations
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]

def pool_of(path):
    used=[int(line.split()[0]) for line in path.read_text().splitlines()]
    return sorted((m//gcd(2,m),m) for m in used)

def joined(x,m,a,q):
    g=gcd(m,q)
    if (a-x)%g:return
    v=q//g;L=m*v
    return (x+m*((a-x)//g*pow(m//g,-1,v)%v))%L if v>1 else x%m,L

def additions(old,q,r):
    # Signed intersections whose sum is the indicator of the current union.
    terms=[(r,q,1)]
    for x,m,sign in old:
        t=joined(x,m,r,q)
        if t is not None:terms.append((*t,-sign))
    return terms,sum((F(s,m) for x,m,s in terms),F(0))

def search(pool,k,incumbent,known,cert=None,prior=None):
    best=incumbent;proof=cert;nodes=0
    def visit(start,used,terms,L,mass):
        nonlocal nodes,best,proof
        nodes+=1;remain=k-len(used)
        if not remain:
            if mass>best or (mass==best and proof is None):best=mass;proof=used
            return
        for i in range(start,len(pool)-remain+1):
            q,absolute=pool[i]
            possible=mass+sum(F(1,j) for j,absd in pool[i:i+remain])
            if possible<best or (proof is not None and possible==best):break
            # Even after removal of this label the remaining k-1 cover at most known.
            if known+F(1,q)<best:break
            if prior and any(prior[k-h]+F(h,q)<=best for h in range(1,remain+1)):break
            for r in range(gcd(q,L)):
                if any(oldq==q and oldr==r for oldabs,oldq,oldr in used):continue
                add,gain=additions(terms,q,r)
                if gain<=0:continue
                visit(i+1,used+[(absolute,q,r)],terms+add,lcm(L,q),mass+gain)
    visit(0,[],[],1,F(0))
    return best,proof,nodes

def lower_fresh(current,groups,limit):
    gains=[]
    for row in groups:
        survival=F(1)
        for q,d in row:
            gains.append(survival/q);survival*=F(q-1,q)
    gains.sort(reverse=True);target=1-current;s=F(0)
    for n,x in enumerate(gains,1):
        if s+x>=target:
            assert x>=F(1,limit+1)
            return n,str(s),str(s+x)
        s+=x

def main():
    used=pool_of(ROOT/'witness-half-no2.txt')
    report=json.loads((ROOT/'one-repeat-repair-bound.json').read_text())
    guesses=[F(1,3),F(2,3),F(7,9),F(8,9),F(17,18),F(35,36)]
    previous=F(0);rows=[]
    for k,guess in enumerate(guesses,1):
        # The explicit lower witness below will be verified by exhaustive search.
        assert guess>previous
        hi=(guess-previous).denominator//(guess-previous).numerator
        pool=[p for p in used if p[0]<=hi]
        best,w,states=search(pool,k,guess,previous)
        assert w is not None
        need,before,reach=lower_fresh(best,report['groups'],report['limit'])
        row=dict(transfers=k,maximum_old_mass=str(best),last_q_cutoff=hi,states=states,witness=w,
                 fresh_needed=need,upper_fresh_mass_for_one_less=before)
        print(k,best,hi,need,states,w,flush=True);rows.append(row);previous=best
    (HERE/'transfer-lower-bounds.json').write_text(json.dumps(rows,indent=2),encoding='ascii')
if __name__=='__main__':main()
