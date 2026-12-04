"""Audit inverse incidences and check the components reachable from the 173 new seeds."""
from collections import Counter,defaultdict
from hashlib import sha256
import json
import sqlite3
import sys
from close import HERE,ROOT,FIRST,read_masks,write_masks,maximal
import audit as geometric

def audit():
    db=sqlite3.connect(f'file:{(HERE/"closure.sqlite").as_posix()}?mode=ro',uri=True)
    seed=dict(db.execute('SELECT mask,level FROM seed'))
    parents={m:(t,r) for m,t,r in db.execute('SELECT mask,total,level FROM parent')}
    assert not db.execute('SELECT 1 FROM seed WHERE done=0 UNION ALL SELECT 1 FROM parent WHERE done=0').fetchone()
    expected={(m,t):(n,c) for m,t,n,c in db.execute('SELECT seed,total,models,classes FROM forward')}
    assert len(expected)==3*len(seed)
    ref,autom={},{}
    def key(n,m):
        k,a=geometric.positive_key(n,int(m,16))
        old=ref.setdefault((n,k),m);assert old==m
        autom[m]=a
    for s in seed:key(17,s)
    for p in parents:key(18,p)
    multiplicity=Counter();classes=Counter();group={}
    def root(m):
        u=m
        while u in group:u=group[u]
        while m in group:
            nxt=group[m];group[m]=u;m=nxt
        return u
    arcs=0;pointed=0
    for s,p,k in db.execute('SELECT seed,parent,multiplicity FROM incidence'):
        assert k and s in seed and p in parents
        n=autom[s]*k;den=autom[p];assert n%den==0
        t=parents[p][0]
        multiplicity[s,t]+=n//den;classes[s,t]+=1
        arcs+=1;pointed+=k
        a,b=root(s),root(p)
        if a!=b:group[a]=b
    assert all(multiplicity[k]==n and classes[k]==c for k,(n,c) in expected.items())
    initial=read_masks(FIRST)
    active={root(s) for s in initial}
    components=defaultdict(Counter);baseline=defaultdict(Counter)
    for m,l in seed.items():components[root(m)]['405']+=1;baseline[root(m)]['rich' if not l else 'other']+=1
    for m,(t,l) in parents.items():components[root(m)][str(t)]+=1
    with173=Counter()
    for a in active:with173.update(components[a])
    census=Counter(tuple(sorted(v.items())) for v in components.values())
    new=Counter(t for p,(t,l) in parents.items() if l)
    allparents=Counter(t for t,l in parents.values())
    fresh={}
    for t in (484,485,486):
        nn,hh=write_masks(HERE/f'all-new-parents-{t}.txt',(p for p,(total,l) in parents.items() if total==t and l>0))
        fresh[t]=dict(count=nn,sha256=hh)
    checksum=sha256()
    for s,p,k in db.execute('SELECT seed,parent,multiplicity FROM incidence ORDER BY seed,parent'):
        checksum.update(f'{s} {p} {k}\n'.encode('ascii'))
    report=dict(seeds=len(seed),parents=allparents,new_seeds=sum(v>0 for v in seed.values()),
                new_parents=fresh,root_count=len(components),components_meeting_173=len(active),
                reachable_from_173=with173,components_meeting_173_breakdown=[dict(components[a]) for a in sorted(active)],
                incidence_classes=arcs,vertex_deletions=pointed,incidence_sha256=checksum.hexdigest(),
                forward_models={t:sum(v[0] for k,v in expected.items() if k[1]==t) for t in (484,485,486)},
                component_size_profiles=[dict(count=v,orders=dict(k)) for k,v in sorted(census.items())])
    (HERE/'manifest.json').write_text(json.dumps(report,indent=2),encoding='utf8')
    print({k:v for k,v in report.items() if k not in ('component_size_profiles','components_meeting_173_breakdown')},flush=True)

if __name__=='__main__':audit()
