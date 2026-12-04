from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys
from run import here, inputs, resultdir,ref

sys.path.insert(0,str(here.parent/'fixed-extremal-18'))
from build_kostochka import igraph

triples={n:list(combinations(range(n),3)) for n in (17,18)}
ids={n:{t:i for i,t in enumerate(ts)} for n,ts in triples.items()}

@lru_cache(None)
def check(n,m):
    edges=[t for i,t in enumerate(triples[n]) if m>>i&1]
    rows=[[0]*n for _ in range(n)]
    for a,b,c in edges:
        rows[a][b]|=1<<c;rows[a][c]|=1<<b;rows[b][c]|=1<<a
    maximal=True
    for i,(a,b,c) in enumerate(triples[n]):
        blocker=rows[a][b]&rows[a][c]&rows[b][c]
        if m>>i&1:assert not blocker
        elif not blocker:maximal=False
    return maximal

@lru_cache(50000)
def positive_key(n,m):
    edges=[t for i,t in enumerate(triples[n]) if m>>i&1]
    graph=igraph.Graph(n=n+len(edges),edges=[(v,n+i) for i,t in enumerate(edges) for v in t])
    colors=[0]*n+[1]*len(edges)
    perm=graph.canonical_permutation(color=colors)[:n]
    assert sorted(perm)==list(range(n))
    inv={v:i for i,v in enumerate(perm)}
    key=sum(1<<ids[n][tuple(sorted(inv[v] for v in t))] for t in edges)
    return key,graph.count_automorphisms(color=colors)

def audit():
    source=[int(s,16) for s in inputs.read_bytes().splitlines()]
    assert len(source)==len(set(source))==1736
    result=[json.loads((resultdir/f'{i:04d}.json').read_bytes()) for i in range(1736)]
    assert all(r['seed']==i and r['source']==f'{source[i]:x}' and r['complete'] for i,r in enumerate(result))
    assert all(m.bit_count()==405 and check(17,m) for m in source)
    children=sorted({int(s,16) for r in result for s in r['children']})
    assert all(m.bit_count()==484 and check(18,m) for m in children)
    known={}
    for i,m in enumerate(source):
        key,aut=positive_key(17,m)
        assert key not in known
        known[key]=i,aut
    class_keys=set();predicted=[set() for _ in source];counts=Counter();external=0;extra_cores={}
    deletions=[[0 if v in t else 1<<ids[17][tuple(i-(i>v) for i in t)] for t in triples[18]] for v in range(18)]
    for m in children:
        key,aut=positive_key(18,m);assert key not in class_keys;class_keys.add(key)
        current=[i for i in range(len(triples[18])) if m>>i&1]
        degrees=[0]*18
        for i in current:
            for v in triples[18][i]:degrees[v]+=1
        mult=Counter()
        for v,d in enumerate(degrees):
            if d!=79:continue
            core=sum(deletions[v][i] for i in current)
            k,_=positive_key(17,core)
            if k in known:mult[k]+=1
            else:
                external+=1
                if k not in extra_cores:extra_cores[k]=ref.cat17.canon(core)
        assert mult
        for k,nv in mult.items():
            i,group=known[k]
            assert (group*nv)%aut==0
            counts[i]+=group*nv//aut
            predicted[i].add(m)
    for i,r in enumerate(result):
        assert counts[i]==r['models'] and predicted[i]=={int(s,16) for s in r['children']}
    old_controls=[]
    for file in sorted((here.parent/'project17').glob('484-*.json')):
        k=int(file.stem.split('-')[1]);r=json.loads(file.read_bytes())
        expected={u for u in r['children'] if check(18,int(u,16))}
        got=set(result[k]['children'])
        assert expected<=got and (not r['complete'] or expected==got)
        old_controls.append(dict(seed=k,complete=r['complete'],retained=len(expected),new=len(got)))
    data=b''.join(f'{s:x}\n'.encode('ascii') for s in children)
    out=here/'level-18-maximal484-high16.txt';out.write_bytes(data)
    if extra_cores:
        extra_masks=sorted(extra_cores.values())
        assert len(extra_masks)==len(set(extra_masks)) and not set(extra_masks).intersection(source)
        (here/'other-405-deletions.txt').write_bytes(b''.join(f'{s:x}\n'.encode('ascii') for s in extra_masks))
    manifest=dict(seeds=len(source),seed_sha256=sha256(inputs.read_bytes()).hexdigest(),classes=len(children),
                  output_sha256=sha256(data).hexdigest(),models=sum(r['models'] for r in result),
                  sum_parent_child_incidences=sum(len(r['children']) for r in result),
                  seeds_with_extension=sum(bool(r['models']) for r in result),
                  nodes=sum(r['nodes'] for r in result),unlisted_405_deletions=external,unlisted_405_classes=len(extra_cores),
                  labelled_sample_comparisons=[r['seed'] for r in result if r['compared_full_link_set']],
                  previous_class_comparisons=old_controls)
    (here/'manifest.json').write_text(json.dumps(manifest,indent=2),encoding='utf8')
    print(json.dumps(manifest),flush=True)

if __name__=='__main__':audit()
