"""Extract a small obstruction from the certified twelve-vertex example."""
from pathlib import Path
from itertools import combinations
from random import Random
import json
from clone_fdf_boundary import ROOT,embeddable

def main():
    src=json.loads((ROOT/'clone-nonfdf-general-12.json').read_text())
    subset=(0,1,2,4,5,6,8);n=len(subset)
    old={tuple(subset.index(i) for i in t) for t in src['edges'] if set(t)<=set(subset)}
    candidate=set(old);best=candidate;rng=Random(500)
    for j in range(25):
        curr=set(old);order=sorted(curr);rng.shuffle(order)
        for t in order:
            if not embeddable(n,curr-{t},general=True)[0]:curr.remove(t)
        if (len(curr),sorted(curr))<(len(best),sorted(best)):best=curr
    ok,clauses,nv,proof=embeddable(n,best,True,True);assert not ok
    assert all(embeddable(n,best-{t},general=True)[0] for t in best)
    tag=ROOT/'clone-nonfdf-general-7';tag.with_suffix('.json').write_text(json.dumps(dict(n=n,source='clone-nonfdf-general-12.json',subset=subset,edges=sorted(best),original_edge_count=len(old),inclusion_minimal=True)),encoding='ascii')
    tag.with_suffix('.cnf').write_text(f'p cnf {nv} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses),encoding='ascii')
    tag.with_suffix('.drat').write_text('\n'.join(proof)+'\n',encoding='ascii')
    print(len(old),len(best),sorted(best))
if __name__=='__main__':main()
