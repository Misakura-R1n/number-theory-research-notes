"""Enumerate block sizes up to permutation for the chosen symmetry and range."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import json
import sys
from collections import Counter
from cyclic_orbits import solve, predicted


def run(item):
    sizes,mode,limit=item
    result=solve(sizes,mode,predicted(sum(sizes))+1,limit)
    if result['answer']=='SAT':
        witness=Path(__file__).with_name('local-trades')/('positive-'+mode+'-'+'-'.join(map(str,sizes))+'.json')
        witness.write_text(json.dumps(result))
        raise RuntimeError('Accepted witness on all quadruples: '+str(witness))
    return result


def partitions(n,k,m=2):
    if k==1:
        if n>=m:
            yield (n,)
        return
    for a in range(m,n//k+1):
        for rest in partitions(n-a,k-1,a):
            yield (a,)+rest


if __name__=='__main__':
    mode=sys.argv[1]
    start,stop,k,spread,limit,workers=map(int,sys.argv[2:])
    out=Path(__file__).with_name('local-trades')/f'orbits-{mode}-{start}-{stop}-k{k}-s{spread}-l{limit}.jsonl'
    rows=[json.loads(s) for s in out.read_text().splitlines()] if out.exists() else []
    finished={tuple(r['sizes']) for r in rows}
    targets=[s for n in range(start,stop+1) for s in partitions(n,k) if max(s)-min(s)<=spread]
    assert finished<=set(targets) and len(rows)==len(finished)
    with out.open('a') as f, ProcessPoolExecutor(workers) as pool:
        for r in pool.map(run,((s,mode,limit) for s in targets if s not in finished),chunksize=1):
            f.write(json.dumps(r)+'\n')
            f.flush()
            rows.append(r)
    assert len(rows)==len(targets)
    summary=dict(mode=mode,orders=[start,stop],blocks=k,spread=spread,limit=limit,
                 cases=len(rows),answers=Counter(r['answer'] for r in rows),nodes=sum(r['nodes'] for r in rows),
                 sha256=sha256(out.read_bytes()).hexdigest())
    out.with_suffix('.json').write_text(json.dumps(summary,indent=2))
    print(summary,flush=True)
