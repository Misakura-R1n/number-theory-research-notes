"""Prepare and replay general link extensions near the known optimal parents."""
from concurrent.futures import ThreadPoolExecutor
from functools import cache, lru_cache
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import json
import os
import subprocess
import sys
from time import monotonic

from two_new_triples import base, index, models, triples
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos500-graph-runtime'))
import igraph


@lru_cache(maxsize=32)
def incidence(raw):
    missing=[t for i,t in enumerate(triples) if not raw>>i&1]
    graph=igraph.Graph(18+len(missing),[(v,18+j) for j,t in enumerate(missing) for v in t])
    return graph,[0]*18+[1]*len(missing)

def edges(raw):
    return {t for i,t in enumerate(triples) if raw>>i&1}

def apply(t,p):
    return tuple(sorted(p[v] for v in t))

def canon(raw):
    graph,color=incidence(raw)
    perm=graph.canonical_permutation(color=color)[:18]
    inv={v:i for i,v in enumerate(perm)}
    return sum(1<<index[apply(t,inv)] for t in edges(raw))

def legal_extras(raw):
    P=edges(raw)
    for t in triples:
        if t in P:continue
        if all(any(tuple(sorted((a,b,v))) not in P for a,b in combinations(t,2))
               for v in range(18) if v not in t):
            yield t

def write_input(raw,dest):
    P=edges(raw)
    assert all(not all(t in P for t in combinations(q,3)) for q in combinations(range(18),4))
    graph,color=incidence(raw)
    group=[p[:18] for p in graph.automorphism_group(color=color)]
    def check(p):
        assert set(p)==set(range(18)) and {apply(t,p) for t in P}==P
    for p in group:check(p)
    reps=[]
    seen=set()
    for v in range(18):
        if v in seen:continue
        orbit=[v];seen.add(v)
        for u in orbit:
            for p in group:
                if p[u] not in seen:seen.add(p[u]);orbit.append(p[u])
        cols=color[:];cols[v]=2
        perms=[p[:18] for p in graph.automorphism_group(color=cols)]
        for p in perms:
            check(p)
            assert p[v]==v
        reps.append((v,perms))
    assert len(seen)==18
    lines=[str(len(P))]+[' '.join(map(str,t)) for t in sorted(P)]+[str(len(reps))]
    for v,perms in reps:
        lines.append(f'{v} {len(perms)}')
        lines.extend(' '.join(map(str,p)) for p in perms)
    dest.write_text('\n'.join(lines)+'\n',encoding='ascii')

def prepare():
    rawdata=json.loads((base/'two-extra-parents.json').read_text())['parents']
    known={canon(int(s['mask'],16)) for s in models}
    singles=json.loads((base.parent/'p519/single-extra/classification.json').read_text())['classes']
    singlekeys={canon(int(s['parent'],16)) for s in singles}
    assert len(known)==len(singlekeys)==16
    folder=base/'two-extra-links'
    folder.mkdir(exist_ok=True)
    work={}
    owners=[]
    @cache
    def terminals(raw):
        k=canon(raw)
        if k in known:return {('known',k)}
        choices=list(legal_extras(raw))
        if choices:
            assert raw.bit_count()<486
            out=set()
            for t in choices:out.update(terminals(raw|(1<<index[t])))
            return out
        return {('single' if k in singlekeys else 'new',k)}
    for source in rawdata:
        raw=int(source['raw'],16)
        k=int(source['canon'],16)
        assert canon(raw)==k
        candidates=terminals(raw)
        # One legal superparent suffices to bound the original parent.
        choice=next((item for item in sorted(candidates) if item[0]=='known'),None)
        if choice is None:choice=next((item for item in sorted(candidates) if item[0]=='single'),None)
        if choice is None:choice=min(candidates,key=lambda x:(x[1] not in work,x[1]))
        kind,mask=choice
        if kind=='new' and mask not in work:
            num=len(work)
            write_input(mask,folder/f'parent-{num}.txt')
            work[mask]=num
        owners.append(dict(source=source['canon'],kind=kind,terminal=format(mask,'x')))
    record=dict(sources=owners,parents=[format(p,'x') for p in work])
    (folder/'catalogue.json').write_text(json.dumps(record),encoding='utf8')
    print('saturated parents requiring test',len(work),flush=True)
    from collections import Counter
    print(Counter(row['kind'] for row in owners),Counter(p.bit_count() for p in work),flush=True)

def run(job):
    folder=base/'two-extra-links'
    n,desired,limit=job
    inp=folder/f'parent-{n}.txt'
    dest=folder/f'parent-{n}-{desired}.json'
    digest=sha256(inp.read_bytes()).hexdigest()
    if dest.exists():
        old=json.loads(dest.read_text())
        if old['input']==digest and old['answer']!='UNKNOWN':return old
    start=monotonic()
    res=subprocess.run([str(base/'general_pivot.exe'),str(inp),str(desired),str(limit)],
                        capture_output=True,check=True,text=True)
    lines=res.stdout.splitlines()
    answer,classes,nodes=lines[0].split()
    assert answer in ('UNSAT','SAT','UNKNOWN')
    result=dict(parent=n,input=digest,answer=answer,classes=int(classes),
                nodes=int(nodes),target=desired,seconds=round(monotonic()-start,2))
    if answer=='SAT':
        rows=list(map(int,lines[1].split()))
        assert len(rows)==18
        P=inp.read_text().splitlines();E={tuple(map(int,t.split())) for t in P[1:1+int(P[0])]}
        for i,j in combinations(range(18),2):
            assert (rows[i]>>j&1)==(rows[j]>>i&1)
            if rows[i]>>j&1:E.add((i,j,18))
        assert len(E)==desired and all(not all(t in E for t in combinations(q,3)) for q in combinations(range(19),4))
        result['witness']=sorted(E)
    dest.write_text(json.dumps(result),encoding='utf8')
    return result

if __name__=='__main__':
    if sys.argv[1]=='prepare':prepare()
    else:
        folder=base/'two-extra-links'
        lo,hi,workers,limit=map(int,sys.argv[1:])
        pop=len(json.loads((folder/'catalogue.json').read_text())['parents'])
        with ThreadPoolExecutor(workers) as pool:
            for rec in pool.map(run,((i,574,limit) for i in range(lo,min(hi,pop)))):
                print(rec['parent'],rec['answer'],rec['nodes'],rec['seconds'],flush=True)

