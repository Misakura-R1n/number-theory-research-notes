"""Independent combinatorial replay for the two-added-triple neighborhood."""
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import json,os,sys

HERE=Path(__file__).resolve().parent
DATA=HERE.parents[1]/"erdos500-19"
sys.path.insert(0,str(Path(os.environ["TEMP"])/"erdos500-graph-runtime"))
import igraph

T=tuple(combinations(range(18),3))
TI={t:i for i,t in enumerate(T)}
Q=[tuple(TI[t] for t in combinations(q,3)) for q in combinations(range(18),4)]
U=(1<<len(T))-1
P2=tuple(combinations(range(18),2))

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def defect(P):
    single=defaultdict(list);double={}
    for q in Q:
        a=tuple(t for t in q if not(P>>t&1))
        assert a
        if len(a)==1:
            single[a[0]].append(sum(1<<t for t in q if t!=a[0]))
        elif len(a)==2:
            assert a not in double
            double[a]=sum(1<<t for t in q if t not in a)
    for cs in single.values():
        assert sum(c.bit_count() for c in cs)==sum(cs).bit_count()==3*len(cs)
    return single,double

def independent_groups(a,b):
    # The two parts of this bipartite graph are the one-defect four-sets.
    # A cross edge records a shared old triangle. Enumerate the smaller part.
    if len(a)>len(b):a,b=b,a
    if len(a)<3:return False
    neighbors=[sum(1<<j for j,y in enumerate(b) if x&y) for x in a]
    return any((i|j|k).bit_count()<=len(b)-3 for i,j,k in combinations(neighbors,3))

def representatives(clauses):
    selected=[[1<<i for i in bits(c)] for c in clauses]
    return [sum(v) for v in product(*selected)]

def minimal_covers(first,second,mixed,choices):
    # Choose one witness for every first-family quadrilateral. On the remaining
    # disjoint second-family quadrilaterals choose one each. Enforce the mixed
    # two-old-face quadrilateral last, then minimize the resulting candidates.
    raw=set()
    for init in choices:
        remaining=[c for c in second if not c&init]
        cost=len(first)+len(remaining)
        if cost>4:continue
        for sel in representatives(remaining):
            D=init|sel
            if not mixed or D&mixed:
                raw.add(D)
            elif cost<4:
                raw.update(D|(1<<i) for i in bits(mixed))
    minimal=set()
    for D in sorted(raw,key=int.bit_count):
        if not any((d&D)==d for d in minimal):minimal.add(D)
    return minimal

def census(model):
    P=int(model["mask"],16);missing=list(bits(U^P))
    assert len(missing)==330
    single,double=defect(P)
    choices={t:representatives(single[t]) for t in missing if len(single[t])<=4}
    stats=Counter();maximal={};seps=Counter();remaining=[]
    for t,u in combinations(missing,2):
        a,b=single[t],single[u]
        separated=independent_groups(a,b)
        if min(len(a),len(b))<3:seps["fewer_than_three"]+=1
        elif separated:seps["two_disjoint_repairs"]+=1
        else:
            seps["overlapping_repairs"]+=1;remaining.append((t,u))
        if max(len(a),len(b))>4:
            stats["at_least_five"]+=1;continue
        stats["pairs_with_at_most_four_each"]+=1
        mixed=double.get((t,u),0)
        if mixed:stats["mixed_quadruple_among_dense_pairs"]+=1
        if len(a)>=len(b):cuts=minimal_covers(a,b,mixed,choices[t])
        else:cuts=minimal_covers(b,a,mixed,choices[u])
        if not cuts:
            stats["no_four_deletions"]+=1;continue
        assert not separated
        stats["pairs_admitting_a_parent"]+=1
        if mixed:stats["mixed_quadruple_among_viable_pairs"]+=1
        allsets=set()
        for D in cuts:
            assert D.bit_count() in (3,4)
            assert all(D&c for c in a+b+([mixed] if mixed else []))
            maxP=(P^D)|(1<<t)|(1<<u)
            assert maxP not in maximal
            maximal[maxP]=(t,u,D)
            stats[f"minimal_{D.bit_count()}_deletions"]+=1
            allsets.add(D)
            if D.bit_count()==3:allsets.update(D|(1<<i) for i in bits(P^D))
        for D in allsets:stats[f"all_{D.bit_count()}_deletions"]+=1
    return stats,seps,remaining,maximal

def positive_labeling(mask):
    # A different incidence graph than the producer: incidences of PRESENT
    # triples. Explicit permutations, checked directly below, certify matches.
    ids=list(bits(mask))
    g=igraph.Graph(n=18+len(ids),edges=[(v,18+i) for i,t in enumerate(ids) for v in T[t]])
    perm=g.canonical_permutation(color=[0]*18+[1]*len(ids))[:18]
    inv=[0]*18
    for j,v in enumerate(perm):inv[v]=j
    h=mapped(mask,inv)
    return h,perm

def mapped(mask,perm):
    return sum(1<<TI[tuple(sorted(perm[v] for v in T[i]))] for i in bits(mask))

def onto(source,p_src,p_dest,dest):
    p=[0]*18
    for a,b in zip(p_src,p_dest):p[a]=b
    assert sorted(p)==list(range(18)) and mapped(source,p)==dest
    return p

def main():
    models=json.loads((DATA/"fixed-extremal-18/kostochka-18.json").read_bytes())
    old=json.loads((DATA/"two-extra-certificates.json").read_bytes())
    sources=json.loads((DATA/"two-extra-parents.json").read_bytes())["parents"]
    recipe=json.loads((DATA/"two-extra-links/catalogue.json").read_bytes())
    index={}
    for row in sources:
        raw=int(row["raw"],16); k,p=positive_labeling(raw)
        assert k not in index
        index[k]=(raw,p,row["canon"])
    allstats=Counter();allsep=Counter();multiplicity=Counter();modeltotals=[]
    digest=sha256()
    for m,model in enumerate(models):
        stats,seps,remaining,cases=census(model)
        assert seps==old[m]["counts"]
        their_remaining={tuple(TI[tuple(q)] for q in pair) for pair in old[m]["remaining"]}
        assert set(remaining)==their_remaining
        allstats.update(stats);allsep.update(seps)
        for raw,(t,u,D) in sorted(cases.items()):
            key,p=positive_labeling(raw)
            target,q,declared=index[key]
            perm=onto(raw,p,q,target)
            digest.update(f"{m} {t} {u} {D:x} {declared} {perm}\n".encode())
            multiplicity[declared]+=1
        print("source K",m,"maximal parents",len(cases),"all legal",stats["all_3_deletions"]+stats["all_4_deletions"],flush=True)
        modeltotals.append(dict(model=m,stats=stats,separation=seps))
    assert multiplicity=={r["canon"]:r["count"] for r in sources}
    by_source={r["canon"]:int(r["raw"],16) for r in sources}
    terminal={s:i for i,s in enumerate(recipe["parents"])}
    assert len(terminal)==len(recipe["parents"])
    wt=[]; promotions=Counter()
    for item in recipe["sources"]:
        raw=by_source[item["source"]];dest=int(item["terminal"],16);target=terminal[item["terminal"]]
        assert item["kind"]=="new"
        after=len(list(bits(dest)))-len(list(bits(raw)))
        assert after in (0,1)
        if after:
            single,_=defect(raw)
            available=[j for j in bits(U^raw) if not single[j]]
        else:available=[None]
        dk,dp=positive_labeling(dest)
        for j in available:
            candidate=raw if j is None else raw|(1<<j)
            k,p=positive_labeling(candidate)
            if k==dk:
                perm=onto(candidate,p,dp,dest)
                wt.append(dict(source=item["source"],terminal_number=target,
                               promoted_triple=j,vertex_permutation=perm));break
        else:raise ValueError("no witnessed containment")
        promotions[after]+=1
    assert len(wt)==len(sources) and {r["source"] for r in wt}==set(by_source)
    assert {r["terminal_number"] for r in wt}==set(terminal.values())
    for tag,n in terminal.items():
        src=DATA/"two-extra-links"/f"parent-{n}.txt"
        log=json.loads((DATA/"two-extra-links"/f"parent-{n}-574.json").read_bytes())
        lines=src.read_text().splitlines();size=int(lines[0])
        E=sum(1<<TI[tuple(map(int,l.split()))] for l in lines[1:size+1])
        assert size==int(tag,16).bit_count() and E==int(tag,16)
        assert not {t for t,c in defect(E)[0].items() if not c}
        assert all(t in defect_cache(E) for t in bits(U^E))
        assert log["parent"]==n and log["target"]==574 and log["answer"]=="UNSAT"
        assert log["input"]==sha256(src.read_bytes()).hexdigest()
    report=dict(stats=allstats,separation=allsep,source_classes=len(index),terminals=len(terminal),
                promotions=promotions,raw_to_representative_sha256=digest.hexdigest(),
                per_model=modeltotals,superparent_mappings=wt)
    (HERE/"coverage-audit.json").write_text(json.dumps(report,indent=2))
    print({k:v for k,v in report.items() if k not in ("per_model","superparent_mappings")})

@lru_cache(None)
def defect_cache(E):return set(defect(E)[0])

if __name__=="__main__":main()
