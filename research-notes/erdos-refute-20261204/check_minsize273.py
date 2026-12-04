"""Independent integer and rational replay of a covering cardinality certificate."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd,isqrt,prod
from pathlib import Path
import json
import sys


def check(path,quota=None,positions=None,counts=None):
    cert=json.loads(Path(path).read_text());B=cert['base'];K=cert['K'];N=cert['limit']
    isprime=bytearray(b'\1')*(2*N+2);isprime[:2]=b'\0\0'
    for k in range(2,isqrt(len(isprime)-1)+1):
        if isprime[k]:
            begin=k*k;isprime[begin::k]=bytes(1+(len(isprime)-1-begin)//k)
    ms=[m for m in range(2,N+1) if isprime[2*m+1]]
    core=tuple(m for m in ms if B%m==0)
    G=tuple(g for g in range(1,B+1) if B%g==0)
    factors={};removed=set();curves={}
    for p,vs in cert['sieves'].items():
        p=int(p)
        assert isprime[p] and B%p and len(set(vs))==len(vs)
        cost=Q();costs=[]
        for m in vs:
            assert m not in removed and m%p==0 and m not in core and 2<=m<=N and isprime[2*m+1]
            t=1
            while m%(p*t)==0:t*=p
            cost+=Q(1,t);costs.append(Q(1,t));removed.add(m)
        assert cost<1;factors[p]=1/(1-cost)
        v=[Q(1)];used=Q()
        for c in sorted(costs,reverse=True):used+=c;v.append(1/(1-used))
        curves[p]=v
    digitcost=[0]*(N+1)
    if cert['degree'] or quota:
        for p in range(2,N+1):
            if not isprime[p]:continue
            v=p
            while v<=N:
                for m in range(v,N+1,v):digitcost[m]+=p-1
                v*=p
    buckets=defaultdict(list)
    by_label=defaultdict(list)
    for m in ms:
        if m in core or m in removed:continue
        w=Q(1,m)*prod(v for p,v in factors.items() if m%p==0)
        if not cert['degree'] or digitcost[m]<K:buckets[gcd(m,B)].append(w)
        if quota or counts:by_label[gcd(m,B)].append((w,m))
    for g in G:buckets[g]=sorted(buckets[g],reverse=True)[:K]
    bitmask=(1<<B)-1
    def rotations(x):return {((x<<j)|(x>>(B-j)))&bitmask for j in range(B)}
    @cache
    def every(S):
        if not S:return {bitmask}
        m=S[-1]
        cuts=[sum(1<<n for n in range(a,B,m)) for a in range(m)]
        return {min(rotations(u&~c)) for u in every(S[:-1]) for c in cuts}
    @cache
    def minimal(S):
        pruned=[];result=[]
        for u in sorted(every(S),key=int.bit_count):
            n=u.bit_count();assert n>0
            if any(v&u==v for size,vs in pruned if size<n for v in vs):continue
            pruned.append((n,rotations(u)))
            result.append(u)
        return result
    @cache
    def profile(u):
        return tuple(Q(g*max(sum(1 for z in range(a,B,g) if u&(1<<z)) for a in range(g)),u.bit_count()) for g in G)
    @cache
    def profiles(S):return {profile(u) for u in minimal(S)}
    required=set();owners=defaultdict(set);pos_by_key=defaultdict(set)
    for owner in product((0,1,2) if cert['full'] else (0,1),repeat=len(core)):
        used=len(core)-owner.count(2)
        if used>K:continue
        ss=[tuple(m for m,j in zip(core,owner) if b==j) for b in (0,1)]
        for a,b in product(profiles(ss[0]),profiles(ss[1])):
            key=(min(a,b),max(a,b),K-used if cert['full'] else K)
            required.add(key)
            owners[key].add(tuple(sorted(((a,len(ss[0])),(b,len(ss[1]))))))
        if positions:
            for u,v in product(minimal(ss[0]),minimal(ss[1])):
                a,b=sorted([profile(u),profile(v)]);t=K-used
                pos_by_key[a,b,t].add((min(u,v),max(u,v),t))
    seen=set();worst=Q();extra=set();pos_required=set()
    for A,C,t,w,claimed in cert['rows']:
        a,b=tuple(map(Q,A)),tuple(map(Q,C));w=Q(w)
        key=(a,b,t)
        assert key in required and key not in seen and 0<=w<=1
        gain=[max(w*x,(1-w)*y) for x,y in zip(a,b)]
        best=sorted((weight*z for z,g in zip(gain,G) for weight in buckets[g]),reverse=True)[:t]
        assert len(best)==t and best[-1]>=max(gain)*prod(factors.values())/N
        value=sum(best,Q());assert value==Q(claimed)
        if value>=1:
            assert quota or positions
            extra.update(owners[key])
            pos_required.update(pos_by_key[key])
        seen.add(key);worst=max(worst,value)
    assert seen==required and worst==Q(cert['worst'])
    if positions:
        supplement=json.loads(positions.read_text());assert cert['full']
        assert supplement['base_certificate']==Path(path).name and supplement['K']==K
        deeper={}
        if counts:
            count_data=json.loads(counts.read_text())
            assert count_data['K']==K and count_data['position_certificate']==positions.name
            deeper={(u,v,t):(Q(h),Q(val)) for u,v,t,h,val in count_data['rows']}
            assert len(deeper)==len(count_data['rows'])
            pool=defaultdict(list)
            for g,terms in by_label.items():
                for weight,m in terms:
                    if cert['degree'] and digitcost[m]>=K:continue
                    ps=[p for p in factors if m%p==0]
                    p=max(ps,key=lambda q:(factors[q],-q)) if ps else 0
                    pool[p,g].append(weight)
            for a in pool:pool[a]=sorted(pool[a],reverse=True)[:K]
        checked=set();highest=Q()
        for u,v,t,w,claimed in supplement['rows']:
            key=(u,v,t)
            assert key in pos_required and key not in checked
            indices=[(s,j) for s,m in enumerate([u,v]) for j in range(B) if m>>j&1]
            den=sum(w);assert len(w)==len(indices) and all(isinstance(a,int) and a>=0 for a in w) and den>0
            V=[]
            for g in G:
                cell_weights=defaultdict(int)
                for (s,x),weight in zip(indices,w):cell_weights[s,x%g]+=weight
                V.append(Q(g*max(cell_weights.values()),den))
            best=sorted((a*wgt for g,a in zip(G,V) for wgt in buckets[g]),reverse=True)[:t]
            assert len(best)==t and best[-1]>=max(V)*prod(factors.values())/N
            cap=sum(best,Q());assert cap==Q(claimed)
            if cap>=1:
                assert counts
                h,target=deeper.pop(key)
                assert h>=max(V)*prod(factors.values())/N
                val=t*h
                for p in [0]+list(curves):
                    terms=sorted((z*wg for g,z in zip(G,V) for wg in pool[p,g]),reverse=True)
                    cv=curves[p] if p else [Q(1)]
                    bounds=[]
                    for i,r in enumerate(cv):
                        y=r/cv[-1]
                        excess=-i*h
                        for val0 in terms:
                            if val0*y<=h:break
                            excess+=val0*y-h
                        bounds.append(excess)
                    val+=max(bounds)
                assert val==target and val<1
            highest=max(highest,cap);checked.add(key)
        assert checked==pos_required and (counts or supplement['unresolved']==0) and not deeper
        if counts:assert count_data['unresolved']==0
        print('verified',len(required),'core profiles,',len(checked),'position certificates and',
              len(count_data['rows']) if counts else 0,'sieve-count certificates; no cover with at most',K,'classes')
        return
    if not quota:
        print('all',len(required),'core cases verified; no cover of',K,'or fewer classes; maximum',float(worst))
        return
    assert cert['full']
    supplement=json.loads(quota.read_text())
    assert supplement['K']==K and supplement['base_certificate']==Path(path).name
    for g in G:by_label[g].sort(reverse=True)
    @cache
    def eligible_top(g,size):
        return [(v,m) for v,m in by_label[g] if digitcost[m]<size][:K]
    @cache
    def top(a,size):
        terms=[(coef*v,m) for coef,g in zip(a,G) for v,m in eligible_top(g,size)]
        if 2**max(0,size-1)>N:
            terms.extend((max(a)*prod(factors.values())/N,-1-j) for j in range(K))
        return sorted(terms,reverse=True)[:K]
    covered=set();refined=Q();count=0
    for row in supplement['rows']:
        a,b=tuple(map(Q,row['a'])),tuple(map(Q,row['b']))
        ja,jb=row['ja'],row['jb'];key=((a,ja),(b,jb))
        assert key in extra and key not in covered
        quota_seen=set()
        for size,method,params,value in row['splits']:
            assert ja<=size<=K-jb and size not in quota_seen
            quota_seen.add(size);la=size-ja;lb=K-size-jb
            A=top(a,size);C=top(b,K-size)
            if method=='a':v=sum((c for c,m in A[:la]),Q())
            elif method=='b':v=sum((c for c,m in C[:lb]),Q())
            else:
                assert method=='dual'
                t,alpha,beta=map(Q,params)
                assert 0<=t<=1 and alpha>=0 and beta>=0
                x={m:c for c,m in A};y={m if m>0 else m-K:c for c,m in C}
                v=la*alpha+lb*beta+sum(max(Q(),t*x.get(m,0)-alpha,(1-t)*y.get(m,0)-beta) for m in x.keys()|y.keys())
            assert v==Q(value) and v<1
            refined=max(refined,v);count+=1
        assert quota_seen==set(range(ja,K-jb+1))
        covered.add(key)
    assert covered==extra and supplement['unresolved']==0 and refined==Q(supplement['worst_refined'])
    print('verified',len(required),'core cases;',count,'supplemental splits; no cover with at most',K,'classes')


if __name__=='__main__':
    for path in map(Path,sys.argv[1:]):
        if path.name.startswith('sieve-count-positions-'):
            check(path.with_name(path.name.removeprefix('sieve-count-positions-')),
                  positions=path.with_name(path.name.removeprefix('sieve-count-')),counts=path)
        elif path.name.startswith('quota-'):check(path.with_name(path.name.removeprefix('quota-')),path)
        elif path.name.startswith('positions-'):check(path.with_name(path.name.removeprefix('positions-')),positions=path)
        else:check(path)
