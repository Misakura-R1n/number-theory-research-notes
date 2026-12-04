"""Glue two 275-edge deletions along their common 14 points."""
from ctypes import c_int,c_uint
from itertools import combinations,combinations_with_replacement
import json
from time import monotonic

from larger import HERE,ladder
from certificate import encode
import recheck


def gluing():
    begin=monotonic()
    parents=set()
    for mask in (HERE/'maximum-chain/level-15.txt').read_text().split():
        edges=ladder.triples(15,int(mask,16))
        for v in range(15):
            cut=[tuple(a-(a>v) for a in e) for e in edges if v not in e]
            assert len(cut)==220
            parents.add(recheck.relabel(14,cut))
    tested=0
    total=0
    for p in parents:
        e=ladder.triples(14,p)
        table=(c_uint*(14*14))()
        for a,b,c in e:
            for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
                table[i*14+j]|=1<<k
                table[j*14+i]|=1<<k
        mins=(c_int*14)(*(55-sum(v in s for s in e) for v in range(14)))
        links=[]
        @recheck.callback
        def save(ptr):
            links.append(tuple(ptr[:14]))
        recheck.lib()(14,55,mins,table,save)
        assert links
        total+=len(links)
        for a,b in combinations_with_replacement(links,2):
            tested+=1
            both=[x&y for x,y in zip(a,b)]
            for vs in combinations(range(14),6):
                if all(not (both[i]>>j&1) for i,j in combinations(vs,2)):
                    w=set(e)
                    for x,rows in ((14,a),(15,b)):
                        w.update((i,j,x) for i,j in combinations(range(14),2) if rows[i]>>j&1)
                    w.update((i,14,15) for i in vs)
                    assert len(w)==336 and all(not all(t in w for t in combinations(q,3))
                        for q in combinations(range(16),4))
                    (HERE/'maximum-chain/witness.json').write_text(json.dumps(
                        dict(n=16,edges=sorted(w),mask=str(encode(16,sorted(w))))),encoding='utf8')
                    raise SystemExit('COUNTEREXAMPLE with 336 edges')
    output=dict(parents14=len(parents),eligible_links=total,unordered_pairs=tested,
                independent_six=0,seconds=round(monotonic()-begin,2))
    (HERE/'maximum-chain/glue16.json').write_text(json.dumps(output),encoding='utf8')
    print(output,flush=True)


if __name__=='__main__':
    gluing()
