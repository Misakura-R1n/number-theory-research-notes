"""Construct candidate refutations from near-extremal K4-free cores."""
from collections import Counter
from itertools import combinations
from math import comb
import argparse
import json
from pathlib import Path
import random
from time import monotonic


class Search:
    def __init__(self,n,r,t,upper_ex,complete_packing,on_hit=None):
        self.n,self.r,self.t,self.upper_ex=n,r,t,upper_ex
        self.need=upper_ex-t+1
        self.es=list(combinations(range(n),r))
        self.qs=list(combinations(range(n),r+1))
        ids={e:i for i,e in enumerate(self.es)}
        self.masks=[sum(1<<ids[e] for e in combinations(q,r)) for q in self.qs]
        self.threshold=len(self.qs)*t//complete_packing
        self.compat=[sum(1<<j for j,k in enumerate(self.masks) if not k&h) for h in self.masks]
        self.stats=Counter()
        self.best=None
        self.on_hit=on_hit

    def pack(self,u,k):
        if k==0:return True
        while u.bit_count()>=k:
            bit=u&-u;u^=bit
            if self.pack(u&self.compat[bit.bit_length()-1],k-1):return True
        return False

    def examine(self,core):
        self.stats["cores"]+=1
        missing=[m&~core for m in self.masks]
        assert all(missing) and core.bit_count()==self.need
        singles=Counter(m for m in missing if m.bit_count()==1)
        blue=[]
        for i,(a,b) in enumerate(zip(self.masks,missing)):
            if a==b:
                gain=1
                while b:
                    x=b&-b;b^=x;gain+=singles[x]
                blue.append((gain,i,a))
        blue.sort()
        if len(blue)<self.t:return
        if sum(b[0] for b in blue[:self.t])>self.threshold:return
        self.stats["eligible_cores"]+=1
        def go(pos,left,used,gain):
            if left==0:
                self.stats["potential_additions"]+=1
                active=sum(1<<i for i,b in enumerate(missing) if b&~used==0)
                count=active.bit_count()
                self.best=count if self.best is None else min(self.best,count)
                if count>self.threshold:return
                self.stats["exact_packing_tests"]+=1
                if self.pack(active,self.t+1):return
                if self.on_hit is not None:
                    self.on_hit(self,core,used,active)
                    return
                # A positive witness must pass independent ex and exact-packing review.
                H=core|used
                path=Path(__file__).with_name(f"candidate-{self.n}-{self.r}-{self.t}.json")
                data=dict(n=self.n,r=self.r,t=self.t,upper_ex=self.upper_ex,
                          edges=[e for i,e in enumerate(self.es) if H>>i&1],
                          mask=hex(H),core=hex(core),cliques=count)
                path.write_text(json.dumps(data,indent=2),encoding="utf8")
                raise RuntimeError(f"candidate saved to {path}")
            for b in range(pos,len(blue)-left+1):
                if gain+sum(item[0] for item in blue[b:b+left])>self.threshold:break
                g,_,bm=blue[b]
                if not bm&used:go(b+1,left-1,used|bm,gain+g)
        go(0,self.t,0,0)


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("n",type=int);ap.add_argument("t",type=int)
    ap.add_argument("--ex",type=int,required=True);ap.add_argument("--packing",type=int,required=True)
    ap.add_argument("--samples",type=int,default=10000);ap.add_argument("--seed",type=int,default=71904)
    ap.add_argument("--base",type=Path);ap.add_argument("--min-source",type=int)
    ap.add_argument("--out",type=Path);a=ap.parse_args()
    home=Path(__file__).resolve().parent
    base=a.base or home.parent/"erdos500-14"/f"level-{a.n}.txt"
    source=[int(x,16) for x in base.read_text().split()]
    search=Search(a.n,3,a.t,a.ex,a.packing)
    source=[x for x in source if x.bit_count()>=max(search.need,a.min_source or 0)]
    population=[(h,[i for i in range(len(search.es)) if h>>i&1]) for h in source]
    rng=random.Random(a.seed);start=monotonic()
    for _ in range(a.samples):
        h,inside=rng.choice(population)
        core=h^sum(1<<j for j in rng.sample(inside,len(inside)-search.need))
        search.examine(core)
    report=dict(n=a.n,t=a.t,sampled=a.samples,source_classes=len(source),seed=a.seed,ex=a.ex,
                known_packing=a.packing,min_observed_cliques=search.best,stats=dict(search.stats),
                seconds=round(monotonic()-start,3))
    print(report,flush=True)
    if a.out:a.out.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
