"""Three links with one old vertex belonging to exactly two color classes."""
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from time import monotonic
from collections import Counter
import gzip,json,sys
import numpy as np
from scipy.optimize import linprog
from fixed_color_cover import Core,orbits,ROOT,ALL,P,T,SCALE
from complete_color import IDPool,CardEnc,EncType,Cadical195

@lru_cache(maxsize=None)
def allowed(x,y):
    return tuple(k for k in range(8) if all(
        (x|y)>>i&1 for i in range(3) if (k & (7^(1<<i)))==(7^(1<<i))))

@lru_cache(maxsize=None)
def pairmax(x,y):
    return max(v.bit_count() for v in allowed(x,y))

@lru_cache(maxsize=None)
def cost(x,y,z):
    L=[allowed(i,j) for i,j in ((x,y),(x,z),(y,z))]
    return sum(pairmax(i,j) for i,j in ((x,y),(x,z),(y,z)))-max(
        a.bit_count()+b.bit_count()+c.bit_count() for a,b,c in product(*L) if not (a&b&c))

class Special(Core):
    def gens(self,mask,z):
        c=[3 if (z>>i&1) else 1 if (mask>>i&1) else 0 for i in range(16)]
        ans=[g[:16] for g in self.graph.automorphism_group(color=c+[2]*(self.graph.vcount()-16))]
        edges=set(self.edges)
        assert all(all(c[i]==c[p[i]] for i in range(16)) and all(tuple(sorted(p[x] for x in t)) in edges for t in self.edges) for p in ans)
        return ans
    def classes(self,sizes):
        # The third group is the one not containing the exceptional old vertex.
        for kk in sorted(set(sizes)):
            r=list(sizes);r.remove(kk);a,b=r[0]-1,r[1]-1
            for z,mz in orbits(ALL,1,self.generators(0),False):
                for C,mc in orbits(ALL^z,kk,self.gens(0,z),False):
                    for A,ma in orbits(ALL^z^C,a,self.gens(C,z),a==b):
                        yield z,A,ALL^z^A^C,C,mz*mc*ma
    def data(self,z,A,B,C):
        tags=[3 if z>>i&1 else 1 if A>>i&1 else 2 if B>>i&1 else 4 for i in range(16)]
        capacity=[pairmax(tags[i],tags[j]) for i,j in P]
        costs=np.array([cost(*(tags[x] for x in e)) for e in self.edges])
        p=[3-tag.bit_count() for tag in tags]
        caps=np.array([sum(v for k,v in enumerate(capacity) if x in P[k])+
                       sum(x in e for e in self.edges)+p[x]-89 for x in range(16)])
        return tags,capacity,costs,caps,sum(capacity)-207
    def linear(self,D):
        tags,capacity,costs,cap,bound=D
        keep=np.flatnonzero(costs)
        columns=np.r_[keep,np.arange(len(self.edges),len(self.edges)+16)]
        mat=self.a[:,columns];target=np.r_[-costs[keep],cap]
        res=linprog(target,A_ub=mat,b_ub=np.ones(len(P)),bounds=(0,32),method='highs');assert res.success
        w=np.floor(res.x[:len(keep)]*SCALE+1e-7).astype(np.int64);z=np.ceil(res.x[len(keep):]*SCALE-1e-7).astype(np.int64)
        w=np.maximum(w,0);z=np.maximum(z,0);vec=np.r_[w,z]
        correction=max(0,int(np.max(mat@vec-SCALE)))
        if correction:
            z+=(correction+1)//2
            vec=np.r_[w,z]
        score=int(-target@vec)
        assert np.all(mat@vec<=SCALE) and np.all(vec>=0)
        if score<=bound*SCALE:return None
        return [[int(j),int(v)] for j,v in zip(columns,vec) if v]
    def sat(self,D,actual,budget,assemble_only=False):
        tags,capacity,costs,cap,bound=D;pool=IDPool();clauses=[]
        ds={p:[pool.id((p,k)) for k in range(max(costs))] for p in P}
        for p,vals in ds.items():
            for x,y in zip(vals,vals[1:]):clauses.append([-y,x])
        for e,c in zip(self.edges,costs):
            if not c:continue
            lits=[v for p in combinations(e,2) for v in ds[p][:c]]
            if c==1:clauses.append(lits)
            else:clauses.extend(CardEnc.atleast(lits,int(c),vpool=pool,encoding=EncType.seqcounter).clauses)
        def atmost(lits,b):clauses.extend(CardEnc.atmost(list(lits),int(b),vpool=pool,encoding=EncType.seqcounter).clauses)
        atmost([v for d in ds.values() for v in d],bound)
        for x in range(16):atmost((v for p,d in ds.items() if x in p for v in d),cap[x])
        if actual:
            links=[{p:pool.id(('L',k,p)) for p in P} for k in range(3)]
            for k,l in enumerate(links):
                for e in self.edges:clauses.append([-l[p] for p in combinations(e,2)])
                atmost((-v for v in l.values()),51)
            degree=[sum(x in e for e in self.edges) for x in range(16)]
            for x in range(16):
                star=[p for p in P if x in p]
                atmost((-l[p] for l in links for p in star),45-(89-degree[x]-(3-tags[x].bit_count())))
                for k,l in enumerate(links):
                    # B + outside k minus x has at most 335 edges on sixteen vertices.
                    atmost((-l[p] for p in star),15-(69-degree[x]))
                    # B plus the other two outside vertices has 489 minus its group size.
                    width=sum(bool(t>>k&1) for t in tags)
                    need=84-width-degree[x]-(not (tags[x]>>k&1))
                    atmost((-links[j][p] for j in range(3) if j!=k for p in star),30-need)
            for p,size in zip(P,capacity):
                a,b=p
                for pattern in range(8):
                    cond=[-links[k][p] if pattern>>k&1 else links[k][p] for k in range(3)]
                    if pattern not in allowed(tags[a],tags[b]):clauses.append(cond)
                    else:
                        need=size-pattern.bit_count()
                        if need>0:clauses.append(cond+[ds[p][min(need,len(ds[p]))-1]])
        if assemble_only:return clauses
        with Cadical195(bootstrap_with=clauses) as sl:
            sl.conf_budget(budget);ans=sl.solve_limited();used=sl.accum_stats()['conflicts']
            if not (ans and actual):return ans,used,None
            model=set(sl.get_model());H=set(self.edges)|{(16,17,18)}
            for k,L in enumerate(links):
                H.update((*p,16+k) for p in sorted(p for p,v in L.items() if v in model)[:69])
                i,j=[s+16 for s in range(3) if s!=k]
                H.update((x,i,j) for x in range(16) if not (tags[x]>>k&1))
            assert len(H)==574 and all(any(t not in H for t in combinations(q,3)) for q in combinations(range(19),4))
            return ans,used,sorted(H)

def main(seed,sizes,budget):
    h=int((ROOT/'../../erdos500-17/level-16.txt').read_text().splitlines()[seed],16);g=Special(h)
    dest=ROOT/'color-covers';dest.mkdir(exist_ok=True)
    out=dest/(f'special-{seed}-'+''.join(map(str,sizes))+'.jsonl')
    with out.open('a') as f:pass
    seen={tuple(r[:4]) for r in (json.loads(l) for l in out.read_text().splitlines()) if r[5]!='pending'}
    stats=Counter();t=monotonic()
    for z,A,B,C,m in g.classes(sizes):
        if (z,A,B,C) in seen:continue
        D=g.data(z,A,B,C);proof=g.linear(D);run=[];verdict='linear'
        if proof is None:
            ans,n,_=g.sat(D,False,budget);run.append([ans,n])
            if ans is False:verdict='cover-unsat'
            else:
                real,n,H=g.sat(D,True,budget);run.append([real,n]);verdict={True:'real',False:'actual-unsat',None:'pending'}[real]
                if real:
                    (dest/f'witness-special-{seed}-{z}-{A}-{B}.json').write_text(json.dumps(H));print('verified all 3876 foursets',flush=True)
        with out.open('a') as f:f.write(json.dumps([z,A,B,C,m,verdict,proof,run],separators=(',',':'))+'\n')
        stats[verdict]+=1
        if verdict=='real':break
    print('special',seed,sizes,dict(stats),round(monotonic()-t,2),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3]))
