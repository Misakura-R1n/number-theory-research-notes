"""Near-extremal cores for directed Erdos 719 search (uses the local 500 enumerator)."""
import argparse
from collections import Counter
from pathlib import Path
import random
import sys
from time import monotonic

from core719 import Search

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"erdos500-17"))
from row_adapter17 import weighted_links, ladder


def run(n,bottom,top,source,out_dir,parents_limit,seed,search):
    rng=random.Random(seed)
    parents=[int(x,16) for x in source.read_text().split()]
    rng.shuffle(parents)
    if parents_limit:parents=parents[:parents_limit]
    seen=set();by=Counter();start=monotonic()
    for i,parent in enumerate(parents):
        edges=ladder.triples(n-1,parent);e=len(edges)
        degrees=[sum(v in q for q in edges) for v in range(n-1)]
        for total in range(bottom,min(top,e*n//(n-3))+1):
            for h,_ in weighted_links(n,edges,degrees,total-e):
                if h in seen:continue
                seen.add(h);by[total]+=1
                if total in search:search[total].examine(h)
        if (i+1)%3000==0:
            print("parents",i+1,"cores",len(seen),"seconds",round(monotonic()-start,2),flush=True)
    if out_dir:
        where=out_dir/f"near-{n}-{bottom}.txt"
        where.write_text("".join(f"{h:x}\n" for h in sorted(seen)),encoding="ascii")
    print(n,"parents",len(parents),"by_edges",dict(by),"seconds",round(monotonic()-start,2),flush=True)
    for e,s in sorted(search.items()):
        print("core",e,dict(s.stats),"best",s.best,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("n",type=int);ap.add_argument("bottom",type=int)
    ap.add_argument("top",type=int);ap.add_argument("source",type=Path);ap.add_argument("--save",action="store_true")
    ap.add_argument("--sample-parents",type=int);ap.add_argument("--seed",type=int,default=71904)
    ap.add_argument("--search-n10",action="store_true")
    a=ap.parse_args()
    search={71:Search(10,3,5,75,30),72:Search(10,3,4,75,30)} if a.search_n10 else {}
    run(a.n,a.bottom,a.top,a.source,HERE if a.save else None,a.sample_parents,a.seed,search)
