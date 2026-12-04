"""Lift individual residual sets through disjoint sheets of fresh CRT primes."""
import argparse,json
from collections import defaultdict
from pathlib import Path
from sympy import divisors,isprime,primerange
import networkx as nx


def pack(S,ds,q):
    loc={}
    for d in ds:
        by={}
        for i,x in enumerate(S):
            r=x%d;by[r]=by.get(r,0)|(1<<i)
        loc[d]=by
    singles=[d for d in ds if len(loc[d])==1]
    layers=[[(d,next(iter(loc[d])))] for d in singles[:q]]
    need=q-len(layers)
    if not need:return layers
    rest=[d for d in ds if len(loc[d])>1]
    if len(rest)<2*need:return
    full=(1<<len(S))-1
    mx={d:max(v.bit_count() for v in loc[d].values()) for d in rest}
    graph=nx.Graph()
    for i,d in enumerate(rest):
        for e in rest[:i]:
            if mx[d]+mx[e]<len(S):continue
            # Once the first residue class is chosen, the first remaining
            # target fixes the complementary class uniquely.
            for r,mask in loc[d].items():
                missing=mask^full
                x=S[(missing&-missing).bit_length()-1]
                if missing&~loc[e][x%e]==0:
                    graph.add_edge(d,e,rs={d:r,e:x%e});break
    pairs=nx.max_weight_matching(graph,maxcardinality=True)
    if len(pairs)<need:return
    for d,e in list(pairs)[:need]:
        rs=graph.edges[d,e]['rs'];layers.append([(d,rs[d]),(e,rs[e])])
    return layers


def lift(seed,order,cap):
    lines=[tuple(map(int,t.split())) for t in Path(seed).read_text().splitlines()]
    T,b,r=lines[0];assert b==1
    used=lines[1:];covered=bytearray(T)
    for m,a in used:covered[a::m]=b'1'*(1+(T-1-a)//m)
    initial={x for x in range(T) if not covered[x]}; assert len(initial)==r
    U=set(initial);ds=divisors(T);results=[]
    for q in order:
        eligible=[d for d in ds if isprime(2*q*d+1)]
        if T%q==0 or len(eligible)<q:continue
        candidates=set()
        for d in ds:
            bins=defaultdict(list)
            for x in U:bins[x%d].append(x)
            candidates.update(tuple(sorted(xs)) for xs in bins.values())
        found=None;best=set()
        for S in sorted(candidates,key=lambda s:(-len(s),s[0])):
            if len(S)<len(best) or len(S)>cap:continue
            layers=pack(S,eligible,q)
            if not layers:continue
            solved={x for x in U if all(any(x%d==a for d,a in z) for z in layers)}
            if len(solved)>len(best):best=solved;found=layers
            if len(best)>=len(S):break
        if found is None:continue
        U-=best
        result={'q':q,'layers':found,'coverage':len(best),'remaining':len(U)}
        results.append(result);print(T,q,len(best),len(U),flush=True)
        if not U:break
    for z in results:
        q=z['q']
        for j,layer in enumerate(z['layers']):
            for d,a in layer:
                # CRT applied to residues mod d and fresh q.
                m=q*d;v=a+d*(((j-a)*pow(d,-1,q))%q)
                assert v%d==a and v%q==j and v<m and isprime(2*m+1)
                used.append((m,v))
    assert len(dict(used))==len(used)
    left={x for x in initial if not any(all(any(x%d==a for d,a in layer) for layer in z['layers']) for z in results)}
    assert left==U
    return {'T':T,'seed':str(seed),'left':sorted(U),'patches':results,'all_classes':used}


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('seed');a.add_argument('output');a.add_argument('--descending',action='store_true');a.add_argument('--cap',type=int,default=500)
    o=a.parse_args();order=list(primerange(3,200))
    if o.descending:order.reverse()
    result=lift(o.seed,order,o.cap)
    Path(o.output).write_text(json.dumps(result,indent=2))
