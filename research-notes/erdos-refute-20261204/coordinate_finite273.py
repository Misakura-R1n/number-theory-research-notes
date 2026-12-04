"""Replay every single prime-axis replacement in specified finite alphabets."""
import json
import sys
from collections import Counter
from pathlib import Path

from coordinate_synth273 import describe, read_rows, synth

def run():
    solver_name=sys.argv[1] if len(sys.argv)>1 else 'cadical195'
    fixed = set(dict(read_rows(Path('coord-seed-34-0.txt'))))
    sources = ['coord-seed-34-1.txt','private-no2-nine.txt','checked-half-no3-10080.txt']
    results=[]; positive=[]
    for name in sources:
        rows,ps=describe(read_rows(Path(name)))
        identity={(p,j):(p,j,{}) for p,e in ps.items() for j in range(e)}
        limit=3 if name=='coord-seed-34-1.txt' else 20
        status,answer,stats=synth(rows,identity,set(),fixed,limit,180,10000,solver_name)
        assert status=='success'
        from private_classes273 import Checker
        checker=Checker(answer)
        assert checker.hole(range(len(answer))) is None
        checker.close()
        positive.append([name,len(answer),len(fixed&dict(answer).keys())])
        for p,e in ps.items():
            for q in [2,3,5,7,11,13,17,19,23,29,31]:
                if p==q:continue
                shape=identity.copy()
                for j in range(e):shape[p,j]=(q,j,{})
                status,answer,stats=synth(rows,shape,set(),fixed,2,240,30000,solver_name)
                results.append([name,p,q,status,dict(stats)])
                if answer:
                    out=Path(f'coord-finite-solution-{name[:-4]}-{p}-{q}.txt')
                    out.write_text(''.join(f'{m} {r}\n' for m,r in answer))
                    print('new cover',out,len(answer),flush=True)
        print(name,Counter(z[3] for z in results if z[0]==name),flush=True)
        Path(f'coord-exhaust-{solver_name}.json').write_text(json.dumps(dict(
            solver=solver_name,soft=sorted(fixed),allowed_shared=2,controls=positive,results=results),indent=2))

if __name__=='__main__':run()
