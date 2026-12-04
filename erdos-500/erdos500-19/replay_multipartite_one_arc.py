"""Independent integer audit of every finite bound and direct four-set check of small orientations."""
from itertools import combinations
from pathlib import Path
from collections import Counter
from math import comb
import json,sys
import numpy as np
ROOT=Path(__file__).resolve().parent/'one-arc-multipartite'

def splits(n,m):
    if n==0:yield ()
    for k in range(min(n,m),0,-1):
        for r in splits(n-k,k):yield (k,)+r

def goal(n):
    a,b,c=n//3,(n+1)//3,(n+2)//3
    return a*b*c+comb(a,2)*b+comb(b,2)*c+comb(c,2)*a

def run_case(w,src,rec):
    n=sum(w);I=sum(comb(x,3) for x in w)
    k=w[src]+min(x for i,x in enumerate(w) if i!=src)
    M=sum(w[i]*w[j] for i,j in combinations(range(len(w)),2))
    target=comb(n,3)-goal(n)
    if rec[0]=='internal':
        assert rec[1]==I+k-2 and rec[1]>=target;return
    if rec[0]=='open':return
    h,den=rec[1:3]
    def cost(a,b,special):
        return min(den*comb(d,2)-h*d-den*d*special for d in range(a,b+1))
    tail=[v*cost(0,n-v,0) for v in w]
    tail[src]+=cost(0,n-w[src],1)-cost(0,n-w[src],0)
    val=den*(I+k-1)+h*M+sum(tail)
    if rec[0] in ('top','pairs'):
        i,j=rec[3:5];a,b=w[i],w[j];s=n-a-b
        markrange=range(a) if src==i else range(b) if src==j else (None,)
        totals=[]
        for rank in markrange:
            # rank is fixed before the word is optimized; each forward word occurs in this DP.
            dp={(0,0):0}
            for useda in range(a+1):
                for usedb in range(b+1):
                    old=dp[useda,usedb]
                    if useda<a:
                        nxt=useda+1,usedb;opp=b-usedb
                        dp[nxt]=min(dp.get(nxt,10**10),old+cost(opp,opp+s,src==i and useda==rank))
                    if usedb<b:
                        nxt=useda,usedb+1;opp=a-useda
                        dp[nxt]=min(dp.get(nxt,10**10),old+cost(opp,opp+s,src==j and usedb==rank))
            totals.append(dp[a,b])
        val+=min(totals)-tail[i]-tail[j]
    assert val==rec[-1] and val>=den*target

def direct(n,record):
    w=record['parts'];p,q=record['hole_parts']
    col=[i for i,c in enumerate(w) for j in range(c)]
    ai=w.index(p);bi=next(i for i in range(len(w)) if i!=ai and w[i]==q)
    missing=tuple(sorted((col.index(ai),col.index(bi))))
    ps={p:i for i,p in enumerate(p for p in combinations(range(n),2) if col[p[0]]!=col[p[1]] and p!=missing)}
    states=np.arange(1<<len(ps),dtype=np.uint64)
    def direction(x,y):
        p=tuple(sorted((x,y)))
        if p not in ps:return np.zeros(len(states),dtype=bool)
        return ((states>>ps[p])&1)==(x>y)
    ts=list(combinations(range(n),3));edges=[]
    for t in ts:
        isedge=np.ones(len(states),dtype=bool)
        for x in t:
            a,b=[i for i in t if i!=x]
            if all(tuple(sorted((x,y))) not in ps for y in (a,b)):
                isedge[:]=False;break
            isedge&=~(direction(x,a)&direction(x,b))
        edges.append(isedge)
    legal=np.ones(len(states),dtype=bool)
    for q in combinations(range(n),4):
        four=np.ones(len(states),dtype=bool)
        for t in combinations(q,3):four&=edges[ts.index(t)]
        legal&=~four
    assert len(states)==record['all_orientations'] and int(np.count_nonzero(legal))==record['counts']['admissible']
    assert int(np.max(np.sum(edges,axis=0)[legal]))==record['maximum']<=goal(n)

def main(ns):
    report=[]
    for n in ns:
        r=json.loads((ROOT/f'{n}.json').read_text());expected={(w,i) for w in splits(n,n) if len(w)>1 for i in range(len(w)) if not i or w[i]!=w[i-1]}
        todo=set()
        for w,i,rec in r['cases']:
            expected.remove((tuple(w),i));run_case(w,i,rec)
            if rec[0]=='open':
                for j in range(len(w)):
                    if j!=i:todo.add((tuple(w),tuple(sorted((w[i],w[j])))))
        assert not expected
        states=0
        if todo:
            for x in json.loads((ROOT/f'{n}-orientations.json').read_text()):
                todo.remove((tuple(x['parts']),tuple(sorted(x['hole_parts']))));direct(n,x);states+=x['all_orientations']
        assert not todo
        report.append([n,len(r['cases']),states])
    print(json.dumps(report,separators=(',',':')))
    (ROOT/'replay.json').write_text(json.dumps(report,indent=2))
if __name__=='__main__':main([int(x) for x in sys.argv[1:]] or list(range(1,24)))
