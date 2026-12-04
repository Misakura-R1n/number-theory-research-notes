"""Check the 4,980 survivors by testing EVERY subset of their clause support."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import json
from pathlib import Path
import numpy as np

HERE=Path(__file__).resolve().parent
DATA=HERE.parents[1]/"erdos500-19"
T=tuple(combinations(range(18),3))

@lru_cache(None)
def masks(size,k):
    return np.array([sum(1<<i for i in sub) for sub in combinations(range(size),k)],dtype=np.uint32)

def counts(clauses):
    support=sorted(set.union(*map(set,clauses)))
    n=len(support)
    ids={t:i for i,t in enumerate(support)}
    local=[sum(1<<ids[t] for t in c) for c in clauses]
    bysize=Counter();minimal=Counter()
    for k in range(5):
        candidates=masks(n,k)
        hits=np.ones(len(candidates),dtype=bool)
        for c in local:hits&=(candidates&c)!=0
        selected=candidates[hits]
        for tot in range(k,5):
            bysize[tot]+=len(selected)*comb(486-n,tot-k)
        for sub0 in selected:
            sub=int(sub0)
            has_private=0
            for c in local:
                x=sub&c
                if x.bit_count()==1:has_private|=x
            if has_private==sub:minimal[k]+=1
    return bysize,minimal

inp=json.loads((DATA/"fixed-extremal-18/kostochka-18.json").read_bytes())
aggregate=Counter();minimal=Counter();viable=0;tested=0
for item in inp:
    b=int(item["mask"],16)
    E={t for i,t in enumerate(T) if b>>i&1}
    low={}
    for t in set(T)-E:
        local=[]
        for v in set(range(18))-set(t):
            c={tuple(sorted((*ab,v))) for ab in combinations(t,2)}
            if c<=E:local.append(c)
        if len(local)<=4:low[t]=local
    for a,b in combinations(low,2):
        clauses=low[a]+low[b]
        q=set(a)|set(b)
        if len(q)==4:
            remaining=set(combinations(sorted(q),3))-{a,b}
            if remaining<=E:clauses=clauses+[remaining]
        allcount,small=counts(clauses)
        tested+=1;viable+=bool(sum(allcount.values()))
        aggregate.update(allcount);minimal.update(small)
expected=json.loads((HERE/"coverage-audit.json").read_bytes())["stats"]
assert tested==expected["pairs_with_at_most_four_each"]
assert viable==expected["pairs_admitting_a_parent"]
assert all(aggregate[k]==expected.get(f"all_{k}_deletions",0) and
           minimal[k]==expected.get(f"minimal_{k}_deletions",0) for k in range(5))
report=dict(tested_pairs=tested,pairs_admitting_parent=viable,legal=aggregate,inclusion_minimal=minimal)
(HERE/"bruteforce-counts.json").write_text(json.dumps(report,indent=2))
print(report)
