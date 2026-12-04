from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import json,os,sys

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]/"erdos500-19"/"fixed-extremal-18"
sys.path.insert(0,str(Path(os.environ["TEMP"])/"erdos500-graph-runtime"))
import igraph

N=18
TS=tuple(combinations(range(N),3))
IDS={t:i for i,t in enumerate(TS)}
TSSET=set(TS)
def edges(h):return {t for i,t in enumerate(TS) if h>>i&1}
def mask(E):return sum(1<<IDS[t] for t in E)
def canon(E):
    miss=sorted(TSSET-E)
    incidence=igraph.Graph(n=N+len(miss),edges=[(v,N+i) for i,t in enumerate(miss) for v in t])
    perm=incidence.canonical_permutation(color=[0]*N+[1]*len(miss))[:N]
    relabel={v:k for k,v in enumerate(perm)}
    return mask(tuple(sorted(relabel[v] for v in t)) for t in E)

def quad_free(P):
    return all(any(t not in P for t in combinations(q,3)) for q in combinations(range(N),4))


def main():
    models=json.loads((BASE/"kostochka-18.json").read_bytes())
    known={canon(edges(int(m["mask"],16))):i for i,m in enumerate(models)}
    counts=Counter()
    groups=defaultdict(list)
    shared=defaultdict(list)
    for k,m in enumerate(models):
        E=edges(int(m["mask"],16))
        assert len(E)==486 and all(sum(v in t for t in E)==81 for v in range(N))
        for t in sorted(TSSET-E):
            choices={v:[tuple(sorted((*p,v))) for p in combinations(t,2)] for v in range(N) if v not in t}
            bs=[v for v,fs in choices.items() if all(f in E for f in fs)]
            if len(bs)!=2:continue
            counts["new triples"]+=1
            for f,g in product(*(choices[v] for v in bs)):
                P=E-{f,g}|{t}
                assert len(P)==485
                if len(set(f)&set(g))==2:
                    counts["shared pair"]+=1
                    shared[canon(P)].append(dict(source=k,t=t,blockers=bs,f=f,g=g,completion=None))
                    continue
                counts["disjoint triangles"]+=1
                deficits={v for v in range(N) if sum(v in h for h in P)==80}
                assert len(deficits)==3 and deficits==set(bs)|(set(f)&set(g))
                c=tuple(sorted(deficits))
                completion=None
                if c not in P:
                    completion=known.get(canon(P|{c}))
                info=dict(source=k,t=t,blockers=bs,f=f,g=g,completion=completion)
                if completion is not None:counts["known regular completion"]+=1
                groups[canon(P)].append(info)
    reps=[]
    for canonical,rows in groups.items():
        assert len(set(r["completion"] for r in rows))==1
        r=rows[0];E=edges(int(models[r["source"]]["mask"],16))
        P=E-{r["f"],r["g"]}|{r["t"]}
        assert quad_free(P)
        reps.append(dict(canonical=f"{canonical:x}",parent=f"{mask(P):x}",
                         witnesses=rows))
    counts["parent classes"]=len(reps)
    counts["uncovered classes"]=sum(r["witnesses"][0]["completion"] is None for r in reps)
    counts["uncovered labels"]=sum(len(r["witnesses"]) for r in reps if r["witnesses"][0]["completion"] is None)
    print(counts,flush=True)
    (HERE/"classification.json").write_text(json.dumps(dict(counts=counts,classes=reps),indent=2))
    extra=[]
    for canonical,rows in shared.items():
        r=rows[0];E=edges(int(models[r["source"]]["mask"],16))
        P=E-{r["f"],r["g"]}|{r["t"]}
        assert quad_free(P)
        extra.append(dict(canonical=f"{canonical:x}",parent=f"{mask(P):x}",witnesses=rows))
    (HERE/"shared-classes.json").write_text(json.dumps(dict(classes=extra),indent=2))
    print("shared-pair parent isomorphism classes",len(extra))

if __name__=="__main__":main()
