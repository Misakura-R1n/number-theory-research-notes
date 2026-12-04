from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
import json
from seeds import HERE,KDIR,FILE,cache,igraph

TS={n:tuple(combinations(range(n),3)) for n in (15,16,17,18)}
IDS={n:{t:i for i,t in enumerate(ts)} for n,ts in TS.items()}
def edges(n,m):return {t for i,t in enumerate(TS[n]) if m>>i&1}
def mask(n,E):return sum(1<<IDS[n][t] for t in E)
def delete(n,E,v):
    return mask(n-1,[tuple(k-(k>v) for k in t) for t in E if v not in t])

@lru_cache(50000)
def positive_key(n,m):
    E=edges(n,m);g=igraph.Graph(n=n+len(E),edges=[(v,n+i) for i,t in enumerate(sorted(E)) for v in t])
    col=[0]*n+[1]*len(E)
    order=g.canonical_permutation(color=col)[:n]
    assert sorted(order)==list(range(n))
    lookup={v:i for i,v in enumerate(order)}
    key=mask(n,[tuple(sorted(lookup[v] for v in t)) for t in E])
    return key,g.count_automorphisms(color=col)

def verify_cache(parents):
    cache.load();views=defaultdict(set)
    assert len(cache.PARENTS)==len(parents)
    for f,ps in zip(parents,cache.PARENTS):
        source=edges(16,f)
        for v,(base,order,rows) in enumerate(ps):
            assert sorted(order)==[i for i in range(16) if i!=v]
            old=edges(15,base)
            first={tuple(sorted(order[i] for i in t)) for t in old}
            other={tuple(sorted((v,order[i],order[j]))) for i,j in combinations(range(15),2)
                   if rows[i]>>j&1}
            assert all((rows[i]>>j&1)==(rows[j]>>i&1) for i,j in combinations(range(15),2))
            assert source==first|other
            views[base].add(rows)
    assert dict(views)==cache.GROUPS
    return dict(deletions=16*len(parents),types=len(views),pointed_views=sum(map(len,views.values())))

def main():
    parents=[int(i,16) for i in FILE.read_bytes().splitlines()]
    cache_report=verify_cache(parents)
    parent_keys={}
    for i,P in enumerate(parents):
        key,aut=positive_key(16,P)
        assert P.bit_count()==335 and key not in parent_keys
        parent_keys[key]=(i,aut)
    cases=[json.loads(l) for f in sorted(HERE.glob("part-*.jsonl")) for l in f.read_bytes().splitlines()]
    assert len(cases)==958 and all(i==r["i"] and r["core"]==f"{parents[i]:x}" for i,r in enumerate(cases))
    children=sorted({int(c,16) for r in cases for c in r["children"]})
    payload=HERE/"level-17-high16.txt"
    if not payload.exists():
        payload.write_bytes(b"".join(f"{c:x}\r\n".encode("ascii") for c in children))
    assert children==[int(i,16) for i in payload.read_bytes().splitlines()]
    classified={};pointed={};multiplicity=Counter();codegree=Counter()
    quads=[sum(1<<IDS[17][t] for t in combinations(q,3)) for q in combinations(range(17),4)]
    for child in children:
        E=edges(17,child)
        assert len(E)==405 and all(child&q!=q for q in quads)
        key,aut=positive_key(17,child)
        assert key not in classified
        classified[key]=child
        all_cores=Counter()
        for v in range(17):
            if sum(v in t for t in E)==70:
                base,_=positive_key(16,delete(17,E,v))
                assert base in parent_keys
                all_cores[base]+=1
        nc=sum(all_cores.values());assert nc
        multiplicity[nc]+=1
        codegree[max(Counter(q for t in E for q in combinations(t,2)).values())]+=1
        for core,vcount in all_cores.items():
            idx,pa=parent_keys[core]
            assert pa*vcount%aut==0
            pointed[idx,child]=(nc==1,pa*vcount//aut)
    single=multiple=0
    for i,r in enumerate(cases):
        E=edges(16,parents[i])
        observed=set()
        for chhex,rows in r["children"].items():
            c=int(chhex,16);observed.add(c)
            data=E|{(a,b,16) for a,b in combinations(range(16),2) if rows[a]>>b&1}
            k,_=positive_key(17,mask(17,data))
            assert classified[k]==c
        expected={k for j,k in pointed if j==i};assert observed==expected
        counts=Counter()
        for c in expected:
            one,num=pointed[i,c]
            counts[one]+=num
        assert counts[True]==r["single"] and counts[False]==r["multi"]
        single+=counts[True];multiple+=counts[False]
    controls=Counter();known=json.loads((KDIR/"kostochka-18.json").read_bytes())
    for m in known:
        E=edges(18,int(m["mask"],16))
        for v in range(18):
            d=delete(18,E,v);Es=edges(17,d)
            assert len(Es)==405
            if any(sum(a in e for e in Es)==70 for a in range(17)):
                k,_=positive_key(17,d);assert k in classified
                controls[f"{classified[k]:x}"]+=1
    assert controls
    audits=[]
    for path in sorted(HERE.glob("check-*.json")):
        audits+=json.loads(path.read_bytes())
    report=dict(input_parent_sha256=sha256(FILE.read_bytes()).hexdigest(),
                output_sha256=sha256(payload.read_bytes()).hexdigest(),
                parent_classes=len(parents),child_classes=len(children),labelled_links=single+multiple,
                single=single,multiple=multiple,child_classes_by_extremal_deletions=multiplicity,
                child_classes_by_maximum_codegree=codegree,
                verified_pointed_parent_child_relations=len(pointed),cache_15_16=cache_report,
                independent_18_vertex_positive_controls=dict(deletions=sum(controls.values()),classes=len(controls)),
                additional_direct_replays=audits)
    (HERE/"manifest.json").write_text(json.dumps(report,indent=2),encoding="utf8")
    print(report,flush=True)
if __name__=="__main__":main()
