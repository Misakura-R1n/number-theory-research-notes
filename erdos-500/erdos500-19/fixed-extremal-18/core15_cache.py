"""Index all 16-point extremal extensions of each labelled 15-point deletion."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
from functools import lru_cache
from time import monotonic
import pickle
from build_kostochka import HERE,igraph

OLD=HERE.parents[1]/"erdos500-17"
V=range(15)
ts15=list(combinations(V,3)); ts16=list(combinations(range(16),3))
pair15=list(combinations(V,2));pos15={t:i for i,t in enumerate(ts15)}

def graph(E):
    comp=[t for t in ts15 if t not in E]
    return igraph.Graph(15+len(comp),[(v,15+i) for i,t in enumerate(comp) for v in t]),[0]*15+[1]*len(comp)

def make():
    groups=defaultdict(set);parents=[]
    axes=[int(x,16) for x in (OLD/"level-16.txt").read_text().split()]
    begin=monotonic()
    for j,m in enumerate(axes):
        E={t for i,t in enumerate(ts16) if m>>i&1}
        views=[]
        for pivot in range(16):
            vv=[v for v in range(16) if v!=pivot]
            ren={v:i for i,v in enumerate(vv)}
            H={tuple(ren[v] for v in t) for t in E if pivot not in t}
            g,color=graph(H)
            order=g.canonical_permutation(color=color)[:15]
            lab={v:i for i,v in enumerate(order)}
            shared=sum(1<<pos15[tuple(sorted(lab[v] for v in t))] for t in H)
            to_old=tuple(vv[v] for v in order)
            a=[0]*15
            for i,k in pair15:
                if tuple(sorted((to_old[i],to_old[k],pivot))) in E:
                    a[i]|=1<<k;a[k]|=1<<i
            a=tuple(a);groups[shared].add(a)
            views.append((shared,to_old,a))
        parents.append(views)
    with (HERE/"core15-index.pickle").open("wb") as f:pickle.dump((parents,dict(groups)),f)
    print("cores",len(groups),"view representatives",sum(map(len,groups.values())),"seconds",round(monotonic()-begin,2),flush=True)

@lru_cache(400)
def all_views(shared):
    seed={t for i,t in enumerate(ts15) if shared>>i&1}
    g,color=graph(seed)
    auto=[tuple(p[:15]) for p in g.automorphism_group(color=color)]
    assert all(sorted(p)==list(V) and {tuple(sorted(p[v] for v in t)) for t in seed}==seed for p in auto)
    raw=GROUPS[shared]
    seen=set(raw);todo=list(raw)
    @lru_cache(None)
    def perm(j,mask):
        return sum(1<<auto[j][v] for v in V if mask>>v&1)
    for r in todo:
        for j,p in enumerate(auto):
            t=[0]*15
            for i,mask in enumerate(r):t[p[i]]=perm(j,mask)
            t=tuple(t)
            if t not in seen:seen.add(t);todo.append(t)
    return [(r,tuple(x.bit_count() for x in r)) for r in todo]

def load():
    global PARENTS,GROUPS
    with (HERE/"core15-index.pickle").open("rb") as f:PARENTS,GROUPS=pickle.load(f)

if __name__=="__main__":make()
