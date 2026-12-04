"""Search four-uniform constructions without assuming an unknown extremal value."""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb,ceil
from pathlib import Path
from random import Random
from time import monotonic

from finite719 import cyclic_cover
from core719 import Search


def run(n, trials, seed):
    from pysat.solvers import Minicard
    rng=Random(seed);r=4;V=set(range(n))
    cover=cyclic_cover(n,n-r)
    if cover is None:raise ValueError("no certified seed covering")
    ground=list(combinations(range(n),r))
    ids={e:i for i,e in enumerate(ground)}
    holes=sum(1<<ids[tuple(sorted(V-set(s)))] for s in cover)
    allmask=(1<<len(ground))-1
    base=allmask^holes;lower=base.bit_count()
    q=comb(n,r+1);s=n-r
    upper_t=(s*len(cover)-q-s)//(r*s-n)
    tested=Counter();recorded=[]

    def hits(search,core,add,active):
        t=search.t
        if active.bit_count()<=(2*r-1)*t:
            tested["pair_cover_sufficient"]+=1
            return
        with Minicard() as sat:
            sat.add_atmost(list(range(1,len(ground)+1)),r*t)
            for i,m in enumerate(search.masks):
                if active>>i&1:
                    sat.add_clause([e+1 for e in range(len(ground)) if m>>e&1])
            if sat.solve():
                tested["small_transversal"]+=1
                return
        data=dict(n=n,r=r,t=t,H=hex(core|add),core=hex(core),cliques=active.bit_count(),
                  edge_score=(core|add).bit_count()-r*t,known_lower_ex=lower,
                  note="local transversal obstruction; global extremal comparison unverified")
        recorded.append(data)
        Path(f"potential-structural-{n}-{r}-{t}.json").write_text(json.dumps(data,indent=2))
        raise RuntimeError(data)

    searches={t:Search(n,r,t,0,ceil(q/n),hits) for t in range(4,upper_t+1)}
    facets=list(combinations(range(n),r-1))
    toggles=[sum(1<<i for i,e in enumerate(ground) if set(f)<=set(e)) for f in facets]
    bases={base}
    # A coboundary toggle changes an even number of the r-faces of every
    # (r+1)-set. Use it only when the seed has odd hole parity everywhere.
    odd=all((holes&m).bit_count()%2 for m in next(iter(searches.values())).masks)
    since=monotonic()
    for i in range(trials):
        t=rng.choice(tuple(searches))
        b=base
        if odd:
            # Small perturbations of the finite verified covering; reject
            # any core too sparse to refute even the input lower bound.
            for _ in range(rng.randrange(5)):
                cand=b^rng.choice(toggles)
                if cand.bit_count()+t>lower:b=cand
        bases.add(b)
        if b.bit_count()+t<=lower:continue
        max_erase=b.bit_count()+t-lower-1
        k=rng.randrange(min(max_erase,9)+1)
        if k:
            points=[i for i in range(len(ground)) if b>>i&1]
            b^=sum(1<<e for e in rng.sample(points,k))
        se=searches[t];se.need=b.bit_count();se.examine(b)
    return dict(n=n,r=r,seed=seed,attempts=trials,distinct_seed_masks=len(bases),
                certified_lower_ex=lower,base_cover=cover,upper_t=upper_t,odd_parity=odd,
                per_t={t:dict(se.stats) for t,se in searches.items()},witness_checks=dict(tested),
                candidates=recorded,seconds=round(monotonic()-since,3))

if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("n",type=int);a.add_argument("--trials",type=int,default=8000)
    a.add_argument("--seed",type=int,default=71912);a.add_argument("--out",type=Path,required=True)
    args=a.parse_args();res=run(args.n,args.trials,args.seed)
    args.out.write_text(json.dumps(res,indent=2)+"\n",encoding="utf8")
    print({k:v for k,v in res.items() if k not in ("base_cover","per_t")},res["per_t"])
