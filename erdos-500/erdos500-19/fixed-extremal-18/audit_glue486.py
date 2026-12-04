"""Cross-check every accepted gluing count against incidence counts from the 16 known children."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
from build_kostochka import HERE,igraph

def point_info(n,edges,need_mask):
    triples=list(combinations(range(n),3))
    missing=[t for t in triples if t not in edges]
    g=igraph.Graph(n+len(missing),[(v,n+i) for i,t in enumerate(missing) for v in t])
    cols=[0]*n+[1]*len(missing)
    aut=g.count_automorphisms(color=cols)
    if not need_mask:return aut
    p=g.canonical_permutation(color=cols)[:n]
    assert sorted(p)==list(range(n))
    inv={v:i for i,v in enumerate(p)}
    relabeled={tuple(sorted(inv[v] for v in t)) for t in edges}
    return sum(1<<i for i,t in enumerate(triples) if t in relabeled),aut

def main():
    cores=HERE.parents[1]/"erdos500-17"/"level-16.txt"
    axes=[int(x,16) for x in cores.read_text().split()]
    numbered={}
    ts16=list(combinations(range(16),3))
    for j,mask in enumerate(axes):
        edges={t for i,t in enumerate(ts16) if mask>>i&1}
        key,aut=point_info(16,edges,True)
        assert key not in numbered
        numbered[key]=(j,aut)
    seeddata=json.loads((HERE/"kostochka-18.json").read_text())
    known={int(x["canonical"],16) for x in seeddata}
    predicted=Counter();classes=[set() for _ in axes]
    ts18=list(combinations(range(18),3))
    flags=twins=0
    for r in seeddata:
        mask=int(r["mask"],16);child=int(r["canonical"],16)
        E={t for i,t in enumerate(ts18) if mask>>i&1}
        autH=point_info(18,E,False)
        for x,y in combinations(range(18),2):
            remaining=[v for v in range(18) if v!=x and v!=y];ren={v:i for i,v in enumerate(remaining)}
            sub={tuple(ren[v] for v in t) for t in E if x not in t and y not in t}
            if len(sub)!=335:continue
            flags+=1
            twin=all((tuple(sorted((x,i,j))) in E)==(tuple(sorted((y,i,j))) in E)
                     for i,j in combinations(remaining,2))
            twins+=int(twin)
            key,autB=point_info(16,sub,True)
            j,ref=numbered[key];assert ref==autB
            predicted[j]+=Fraction(autB*(1+int(twin)),autH)
            classes[j].add(child)
    received=(HERE/"glue486-0-958.txt").read_bytes()
    rows=[r.split() for r in received.decode("ascii").splitlines()]
    assert len(rows)==len(axes)==958
    actual=0;links=0;seen=set()
    for i,row in enumerate(rows):
        k,g,pairs=map(int,row[2:5])
        found={int(x,16) for x in row[5:]}
        assert int(row[0])==i and int(row[1],16)==axes[i]
        assert g<=k and pairs==predicted[i] and found==classes[i]
        links+=k;actual+=pairs;seen|=found
    assert seen==known
    report=dict(cores=len(axes),labeled_links=links,compatible_unordered_pairs=actual,
                positive_cores=sum(bool(s) for s in classes),classes=len(seen),
                colored_pair_flags_of_known_children=flags,twin_pair_flags=twins,
                per_core_mass_and_children_match=True,input_sha256=sha256(cores.read_bytes()).hexdigest(),
                output_sha256=sha256(received).hexdigest())
    (HERE/"glue486-audit.json").write_text(json.dumps(report,indent=2),encoding="utf8")
    print(report)

if __name__=="__main__":main()
