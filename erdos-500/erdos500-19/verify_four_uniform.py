"""Independent finite verifier for all positive integer weights of four-type substitutions."""
from itertools import combinations, permutations, product
from math import comb
from collections import Counter
import numpy as np

k=4
V=tuple(range(k))
pairs=tuple(combinations(V,2))
tri=tuple(combinations(V,3))
perms=list(permutations(V))

def data(code):
    arcs=set()
    for j,(a,b) in enumerate(pairs):
        q=code//3**j%3
        if q:arcs.add((a,b) if q==1 else (b,a))
    return arcs

def images(arcs,mask):
    for p in perms:
        row={(p[a],p[b]) for a,b in arcs}
        code=sum((1 if (a,b) in row else 2 if (b,a) in row else 0)*3**j for j,(a,b) in enumerate(pairs))
        new=sum(1<<tri.index(tuple(sorted(p[i] for i in t))) for j,t in enumerate(tri) if mask>>j&1)
        yield code,new

def catalogue():
    records=[]
    for t in range(729):
        A=data(t)
        sinks=set(V)-{a for a,b in A}
        def adjacent(a,b):return (a,b) in A or (b,a) in A
        possible=0;allow=0
        for j,tr in enumerate(tri):
            if all(sum((i,v) in A for v in tr)<=1 for i in tr):
                possible|=1<<j
                if all(any(adjacent(i,v) for v in tr) for i in tr):allow|=1<<j
        full=all(adjacent(a,b) or all(adjacent(a,c)==adjacent(b,c) for c in V) for a,b in pairs)
        cyclic=any(all((p[i],p[(i+1)%4]) in A for i in range(4)) and not adjacent(p[0],p[2]) and not adjacent(p[1],p[3]) for p in perms)
        alone={a for a in V if all(a==b or adjacent(a,b) for b in V)}
        records.append((A,sinks,possible,allow,full and not cyclic,alone))
    valid=misses=0
    reps=[];seen=set()
    for code,(A,sinks,possible,*_) in enumerate(records):
        containers=[allow for B,_,_,allow,full,alone in records if full and A<=B and sinks<=alone]
        for mask in range(15):
            if mask&~possible:continue
            valid+=1
            if any(not mask&~allow for allow in containers):continue
            misses+=1
            if any(not mask>>j&1 and (mask|1<<j)!=15 and possible>>j&1 for j in range(4)):continue
            if (code,mask) in seen:continue
            # Use a stable representative irrespective of submask traversal.
            orbit=set(images(A,mask));seen|=orbit
            rep_code=min(c for c,_ in orbit)
            rep_mask=max(m for c,m in orbit if c==rep_code)
            reps.append((rep_code,rep_mask))
    assert (valid,misses,len(seen),len(reps))==(5689,684,480,25)
    return reps

def choose2(n):return n*(n-1)//2

def turan(n):
    a,b,c=n//3,(n+1)//3,(n+2)//3
    return a*b*c+choose2(a)*b+choose2(b)*c+choose2(c)*a

def points(deg):
    return [(a,b,c,d) for a in range(deg+1) for b in range(deg-a+1) for c in range(deg-a-b+1) for d in range(deg-a-b-c+1)]

def difference_matrix(pts):
    M=[]
    for a in pts:
        row=[]
        for b in pts:
            coef=(-1)**abs(sum(a)-sum(b))
            for x,y in zip(a,b):coef*=comb(x,y)
            row.append(coef)
        M.append(row)
    return np.array(M,dtype=np.int64)

def multiplier_table(deg):
    src=points(deg-1);idx={p:j for j,p in enumerate(src)};dst=points(deg)
    maps=[];factors=[]
    for i in range(5):
        rows=[];cols=[];coeff=[]
        for j,alpha in enumerate(dst):
            v=list(alpha)
            if i==4:factor=1+sum(v)
            else:factor=v[i];v[i]-=1
            if tuple(v) in idx and factor:
                rows.append(j);cols.append(idx[tuple(v)]);coeff.append(factor)
        maps.append((rows,cols));factors.append(np.array(coeff,dtype=np.int64))
    return [(r,c,f) for (r,c),f in zip(maps,factors)]

def run():
    reps=catalogue();history=Counter()
    pts=points(3);P=np.array(pts);M=difference_matrix(pts)
    multipliers={d:multiplier_table(d) for d in range(4,13)}
    residues=np.array(list(product(range(3),repeat=4)))
    for code,mask in reps:
        A=data(code);sinks=set(V)-{i for i,j in A}
        for perm in perms:
            base=1+np.cumsum(residues,axis=1)
            inc=3*np.cumsum(P,axis=1)
            inv=np.argsort(perm)
            X=(base[:,None,:]+inc[None,:,:])[:,:,inv]
            total=turan(X.sum(axis=2))
            for i in sinks:total-=turan(X[:,:,i])
            for i,j in A:total-=choose2(X[:,:,i])*X[:,:,j]
            for j,(a,b,c) in enumerate(tri):
                if mask>>j&1:total-=X[:,:,a]*X[:,:,b]*X[:,:,c]
            dcoef=total@M.T
            if (code,mask)==(43,13):
                # Merging type 3 into type 1 adds w[2]*choose(w[3],2) and loses T(w[3]).
                good=(3*base[:,inv[2]]>=base[:,inv[3]]-2) & np.all(3*inc[:,inv[2]]>=inc[:,inv[3]])
                history['three-part']+=int(good.sum());dcoef=dcoef[~good]
            for deg in range(3,13):
                passed=np.all(dcoef>=0,axis=1)
                history[deg]+=int(passed.sum());dcoef=dcoef[~passed]
                if not len(dcoef):break
                assert deg<12,(code,mask,perm,len(dcoef))
                assert int(np.abs(dcoef).max())*(2*(deg+1)+1)<2**62
                ext=np.zeros((len(dcoef),len(points(deg+1))),dtype=np.int64)
                for rows,cols,f in multipliers[deg+1]:ext[:,rows]+=dcoef[:,cols]*f
                dcoef=ext
    assert sum(history.values())==48600
    print(reps);print(dict(history))
if __name__=='__main__':run()

