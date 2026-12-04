"""Check promoted-parent coverage, 335 outputs and the general solver on known controls."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import subprocess

from nearby_links import base, canon, edges, legal_extras, models, write_input


def main():
    folder=base/'two-extra-links'
    recipe=json.loads((folder/'catalogue.json').read_text())
    groups=json.loads((base/'two-extra-parents.json').read_text())['parents']
    assert len(groups)==len(recipe['sources'])==343
    parents={p:i for i,p in enumerate(recipe['parents'])}
    assert len(parents)==335
    nodes=classes=0
    def verify_mapping(raw,target):
        if raw.bit_count()==target.bit_count():return canon(raw)==target
        return any(verify_mapping(raw|(1<<index[t]),target) for t in legal_extras(raw))
    from two_new_triples import index
    for a,b in zip(groups,recipe['sources']):
        assert b['source']==a['canon'] and b['kind']=='new'
        assert b['terminal'] in parents and verify_mapping(int(a['raw'],16),int(b['terminal'],16))
    for raw,n in parents.items():
        file=folder/f'parent-{n}.txt'
        rows=file.read_text().splitlines()
        P={tuple(map(int,t.split())) for t in rows[1:1+int(rows[0])]}
        assert P==edges(int(raw,16))
        result=json.loads((folder/f'parent-{n}-574.json').read_text())
        assert result['input']==sha256(file.read_bytes()).hexdigest()
        assert result['parent']==n and result['answer']=='UNSAT' and result['target']==574
        nodes+=result['nodes'];classes+=result['classes']
    controls=[]
    for i,definition in enumerate(models):
        mask=int(definition['mask'],16);P=edges(mask)
        inp=folder/f'known-control-{i}.txt'
        write_input(mask,inp)
        for desired in (573,574):
            out=subprocess.check_output([str(base/'general_pivot.exe'),str(inp),str(desired),'5000000000'],
                                        text=True).splitlines()
            answer=out[0].split()[0]
            assert answer==('SAT' if desired==573 else 'UNSAT')
            if answer=='SAT':
                adj=list(map(int,out[1].split()))
                assert all(not (a>>i&1) for i,a in enumerate(adj))
                assert all((adj[i]>>j&1)==(adj[j]>>i&1) for i,j in combinations(range(18),2))
                E=P|{(i,j,18) for i,j in combinations(range(18),2) if adj[i]>>j&1}
                assert len(E)==573 and all(not all(t in E for t in combinations(q,3)) for q in combinations(range(19),4))
            controls.append([i,desired,answer])
    report=dict(all_pairs=16*330*329//2,sources=343,saturated_parents=335,
                saturated_sizes=dict(Counter(int(k,16).bit_count() for k in parents)),
                pivot_classes=classes,search_nodes=nodes,controls=controls)
    (folder/'audit.json').write_text(json.dumps(report,indent=2),encoding='utf8')
    print({k:v for k,v in report.items() if k!='controls'},'controls',len(controls),flush=True)


if __name__=='__main__':main()

