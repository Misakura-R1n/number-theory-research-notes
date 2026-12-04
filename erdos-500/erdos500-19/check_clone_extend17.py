from collections import Counter
from itertools import combinations
from pathlib import Path
import json
T=list(combinations(range(17),3))
base=Path(__file__).resolve().parent
def expand(row):
    raw,_,score,i,a,j,b,r=row.split()
    h=int(raw,16);score,i,a,j,b,r=map(int,(score,i,a,j,b,r))
    old={t for k,t in enumerate(T) if h>>k&1}
    edges=set(old)
    for idx,mask,ext in ((i,a,17),(j,b,18)):
        for p,q in combinations(range(17),2):
            ok=(mask>>(q if p==idx else p)&1) if idx in (p,q) else tuple(sorted((p,q,idx))) in old
            if ok:edges.add((p,q,ext))
    edges.update((v,17,18) for v in range(17) if r>>v&1)
    assert len(edges)==score
    assert all(any(t not in edges for t in combinations(q,3)) for q in combinations(range(19),4))
    return score,sorted(edges)
def main():
    hist=Counter()
    for row in (base/'clone-extension79.txt').read_text().splitlines():
        score,edges=expand(row);hist[score]+=1
        if score>=574:(base/'new405-counterexample.json').write_text(json.dumps(edges))
    assert sum(hist.values())==79
    print(sorted(hist.items()))
if __name__=='__main__':main()

