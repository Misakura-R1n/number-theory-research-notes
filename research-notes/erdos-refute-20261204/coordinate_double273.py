"""Joint, independent changes of both low prime coordinates."""
from argparse import ArgumentParser
from pathlib import Path
from collections import Counter
import json
from coordinate_synth273 import read_rows,describe,synth


def run(a):
    fixed=set(dict(read_rows(Path('coord-seed-34-0.txt'))))
    records=[];status_count=Counter()
    for name in ['coord-seed-34-1.txt','private-no2-nine.txt','checked-half-no3-10080.txt']:
        rows,ps=describe(read_rows(Path(name)))
        base={(p,j):(p,j,{}) for p,e in ps.items() for j in range(e)}
        for q in a.pool:
            for t in a.pool:
                shape=base.copy()
                for p,u in [(2,q),(3,t)]:
                    for j in range(ps[p]):shape[p,j]=(u,j,{})
                status,ans,stats=synth(rows,shape,set(),fixed,a.budget,a.iterations,a.conflicts,a.solver,{2,3})
                records.append([name,q,t,status,dict(stats)]);status_count[status]+=1
                if ans:
                    out=Path(f'coord-double-success-{a.budget}-{name[:-4]}-{q}-{t}.txt')
                    out.write_text(''.join(f'{m} {r}\n' for m,r in ans))
                    print('certificate',out,len(ans),flush=True)
            print(name,q,status_count,flush=True)
            Path(f'coord-double-{a.budget}-{a.solver}.json').write_text(json.dumps(records,indent=2))


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--pool',nargs='+',type=int,default=[2,3,5,7,11,13,17,19,23,29,31])
    p.add_argument('--solver',default='cadical195');p.add_argument('--budget',type=int,default=2)
    p.add_argument('--iterations',type=int,default=220);p.add_argument('--conflicts',type=int,default=5000)
    run(p.parse_args())
