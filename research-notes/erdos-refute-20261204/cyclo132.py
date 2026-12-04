"""Complete search on sums of at most two roots of unity; exact cyclotomic distance labels."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import argparse, json, sys
from sympy import Poly, Symbol, cyclotomic_poly

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'odd-component-research/k8-fermat2/fastlib'))
from flint import arb,ctx

def bits(xs):
    while xs:
        bit=xs&-xs; yield bit.bit_length()-1; xs-=bit

def search(m,layers,minimum):
    x=Symbol('x'); phi=list(reversed(Poly(cyclotomic_poly(m,x),x).all_coeffs())); phi=list(map(int,phi)); deg=len(phi)-1
    powers=[(1,)+(0,)*(deg-1)]
    for j in range(m-1):
        a=(0,)+powers[-1]; powers.append(tuple(a[i]-a[-1]*phi[i] for i in range(deg)))
    def vector(word):return tuple(sum(powers[i%m][j] for i in word) for j in range(deg))
    pts={vector(w):w for k in range(layers+1) for w in combinations_with_replacement(range(m),k)}
    names=sorted(pts);words=[pts[v] for v in names]; order=len(words); index={t:i for i,t in enumerate(names)}
    by_dist={};matrix=[[None]*order for i in range(order)]
    def norm(a,b):
        w=a+tuple((i+m//2)%m for i in b)
        return vector(tuple((i-j)%m for i in w for j in w))
    for i in range(order):
        for j in range(i):
            d=norm(words[i],words[j]);by_dist.setdefault(d,[]).append((i,j));matrix[i][j]=matrix[j][i]=d
    ctx.prec=128
    cos=[(2*arb.pi()*i/m).cos() for i in range(deg)]; av={d:sum(c*v for c,v in zip(cos,d)) for d in by_dist}
    labels=sorted(by_dist,key=lambda d:float(av[d])); assert all(av[x]<av[y] for x,y in zip(labels,labels[1:]))
    ranks={d:i+1 for i,d in enumerate(labels)}
    M=[[ranks[d] if d is not None else 0 for d in row] for row in matrix]
    # A selected nonempty piece of a connected edge component can be extended
    # to that component without decreasing edges-vertices. Forests and single-
    # cycle components never yield positive excess on any induced subset.
    rich=[False]*(len(labels)+1)
    adj=[{} for i in range(order)]
    for d,l in ranks.items():
        g=[set() for i in range(order)]
        for i,j in by_dist[d]:
            g[i].add(j);g[j].add(i)
            adj[i][l]=adj[i].get(l,0)|(1<<j);adj[j][l]=adj[j].get(l,0)|(1<<i)
        rem=set(range(order));
        while rem:
            v=rem.pop();stack=[v];edges=sz=0
            while stack:
                i=stack.pop();sz+=1;edges+=len(g[i]);nb=rem&g[i];rem-=nb;stack.extend(nb)
            if edges>2*sz:rich[l]=True;break
    perms=[[index[vector(tuple((shift+sign*n)%m for n in w))] for w in words] for sign in (1,-1) for shift in range(m)]
    covered=set(); stats=Counter(); hits=[]
    for di,d in enumerate(labels,1):
        valid=[sum(mask for v,mask in row.items() if v==di or v<di and rich[v]) for row in adj]
        for i,j in by_dist[d]:
            pair=(j,i)
            if pair in covered:continue
            covered.update(tuple(sorted((perm[i],perm[j]))) for perm in perms)
            stats['diameter_orbits']+=1
            def visit(S,U):
                stats['states']+=1
                while True:
                    if (S|U).bit_count()<minimum:return
                    req=max(minimum,S.bit_count()); V=S|U
                    bad=0; used=Counter();howmany=Counter();sv=list(bits(S));vs=list(bits(V))
                    for ii,a in enumerate(sv):
                        for b in sv[:ii]:used[M[a][b]]+=1
                    for ii,a in enumerate(vs):
                        for b in vs[:ii]:howmany[M[a][b]]+=1
                    for dd,e in howmany.items():
                        if dd==di or e>req:continue
                        if used[dd]:return
                        for v in sv:bad|=adj[v].get(dd,0)&U
                    if not bad:break
                    U&=~bad
                if not U:
                    if all(t==di or e>S.bit_count() for t,e in used.items()):
                        witness=[words[i] for i in sv];hits.append(witness);print('HIT',m,witness,flush=True)
                    return
                v=min(bits(U),key=lambda a:(valid[a]&U).bit_count()); rem=U&~(1<<v)
                visit(S,rem);visit(S|1<<v,rem&valid[v])
            visit((1<<i)|(1<<j),valid[i]&valid[j])
    assert len(covered)==order*(order-1)//2
    return dict(m=m,layers=layers,minimum=minimum,host_size=order,distances=len(labels),globally_can_be_rich=sum(rich),stats=stats,hits=hits)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('m',type=int);ap.add_argument('--layers',type=int,default=2);ap.add_argument('--min',type=int,default=7);o=ap.parse_args();assert o.m%2==0
    result=search(o.m,o.layers,o.min);print(result,flush=True)
    (HERE/f'cyclo-{o.m}-{o.layers}-{o.min}.json').write_text(json.dumps(result,indent=2)+'\n')
