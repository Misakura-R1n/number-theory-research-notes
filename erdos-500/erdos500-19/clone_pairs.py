"""Exact pair-cloning tests on frozen finite tetrahedron-free 3-graphs."""
from functools import cache
from itertools import combinations
from collections import Counter
from pathlib import Path
import argparse,json

ROOT=Path(__file__).resolve().parent

def audit(n,mask):
    triples=list(combinations(range(n),3));edges=[a for i,a in enumerate(triples) if mask>>i&1];E=set(edges)
    degree=[0]*n;links=[[0]*n for _ in range(n)];full=(1<<n)-1
    for i,j,k in edges:
        for u,v,w in [(i,j,k),(j,k,i),(k,i,j)]:
            degree[u]+=1;links[u][v]|=1<<w;links[u][w]|=1<<v
    runs=[]
    for u,nb in enumerate(links):
        @cache
        def alpha(W):
            if not W:return 0
            v=(W&-W).bit_length()-1;x=W^(1<<v)
            return max(alpha(x),1+alpha(x&~nb[v]))
        @cache
        def ways(W):
            if not W:return 1
            v=(W&-W).bit_length()-1;x=W^(1<<v);rest=x&~nb[v];a=alpha(W)
            return (ways(x) if alpha(x)==a else 0)+(ways(rest) if 1+alpha(rest)==a else 0)
        for v in range(n):
            if v==u:continue
            W=full^(1<<u)^(1<<v);s=nb[v].bit_count();a=alpha(W)
            same=all((nb[i]&W)==(links[v][i]&W) for i in range(n) if W>>i&1)
            runs.append((u,v,degree[u]-degree[v]+a-s,s,a,same,ways(W)))
    stats={str((r,same)):k for (r,same),k in sorted(Counter((g,w) for u,v,g,s,a,w,k in runs).items())}
    return dict(n=n,e=len(edges),gain_twin=stats,already_twins=sum(w for u,v,g,s,a,w,k in runs)//2,nonlosing_new=sum(g>=0 and not w for u,v,g,s,a,w,k in runs),max_new=max((g for u,v,g,s,a,w,k in runs if not w),default=None),neutral_retune=sum(k-1 for u,v,g,s,a,w,k in runs if g==0 and w)//2,pairs=runs)

def run():
    ls=json.loads((ROOT/'fixed-extremal-18/kostochka-18.json').read_text());out=[]
    for t in ls:
        r=audit(18,int(t['mask'],16));r['name']=t['rows_bottom_to_top'];out.append(r);print(r['name'],r['already_twins'],r['nonlosing_new'],r['max_new'],r['neutral_retune'])
    (ROOT/'clone-pairs-18.json').write_text(json.dumps(out,separators=(',',':')),encoding='ascii')

if __name__=='__main__':run()
