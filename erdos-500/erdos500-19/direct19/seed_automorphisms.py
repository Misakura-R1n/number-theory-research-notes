from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import os,sys,json
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos500-graph-runtime'))
import igraph
triples=list(combinations(range(17),3))
sets=[sum(1<<v for v in q) for q in combinations(range(17),4)]
def permute(m,g):
    return sum(1<<g[j] for j in range(17) if m>>j&1)
def get(mask):
    missing=[t for i,t in enumerate(triples) if not mask>>i&1]
    g=igraph.Graph(17+len(missing),[(x,17+i) for i,t in enumerate(missing) for x in t])
    generators=[p[:17] for p in g.automorphism_group(color=[0]*17+[1]*len(missing))]
    for p in generators:assert {tuple(sorted(p[i] for i in t)) for t in missing}==set(missing)
    return generators
if __name__=='__main__':
    masks=Path('seeds17.txt').read_text().splitlines()
    table=[];cnt=Counter()
    for ms in masks:
        p=get(int(ms,16));table.append(p);cnt[len(p)]+=1
    Path('generators.json').write_text(json.dumps(table,separators=(',',':')))
    print(cnt)
