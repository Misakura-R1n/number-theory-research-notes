"""Search for smaller exact no-2 covers from independent high prime-axes."""
from collections import Counter
from pathlib import Path
from random import Random
import json

from coordinate_synth273 import read_rows, describe, synth
from private_classes273 import Checker


def reduce_rows(rows):
    checker=Checker(rows);gates=set(checker.gates);checker.negative={}
    assert checker.witness(list(gates)) is None
    for i in reversed(range(len(rows))):
        gate=checker.gates[i];rest=gates-{gate}
        if checker.witness(list(rest)) is None:gates=rest
    checker.close()
    return [row for i,row in enumerate(rows) if checker.gates[i] in gates]


def main():
    rows,ps=describe(read_rows(Path('private-no2-nine.txt')))
    identity={(p,j):(p,j,{}) for p,e in ps.items() for j in range(e)}
    rng=Random(273031);counts=Counter();best=181;record=None;seen=set()
    for n in range(450):
        sh=identity.copy()
        axes=rng.sample([5,7,11,13,17],rng.choice([1,1,2,2,3]))
        for p in axes:
            q=rng.choice([q for q in (2,3,5,7,11,13,17,19,23) if q!=p and q<=p+6])
            for j in range(ps[p]):sh[p,j]=(q,j,{})
        key=tuple(sorted((p,sh[p,0][0]) for p in axes))
        if key in seen:continue
        seen.add(key)
        status,ans,stats=synth(rows,sh,{2},set(),0,120,4000)
        counts[status]+=1
        if ans:
            ans=reduce_rows(ans)
            if len(ans)<best:
                best=len(ans);record=key
                Path('coord-shorten-no2.txt').write_text(''.join(f'{m} {r}\n' for m,r in ans))
                print('shorter',best,key,flush=True)
        if n%50==0:print(n,counts,flush=True)
    result=dict(counts=counts,shortest=best,shape=record)
    print(result,flush=True);Path('coord-shorten.json').write_text(json.dumps(result,indent=2))

if __name__=='__main__':main()
