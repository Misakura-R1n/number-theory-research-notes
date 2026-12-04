from pathlib import Path
import hashlib,json,sys
from math import prod
from check import HERE,B,L,H,RS,bounds
from wheel import wheel

POINTS=HERE.parent/'continuous-audit'/'points-1e19.jsonl'
def verify(require_cpu):
    found=set()
    low_count=None;high_count=None
    all_j={}
    for encoded in POINTS.read_bytes().splitlines():
        row=json.loads(encoded)
        n,j=row['n'],row['j']
        assert L<n<=H and 0<j<n and n not in found
        m=n-j
        ds=set()
        for d in row['divisors']:
            assert d>0 and m%d==0
            ds.update((d,m//d))
        assert len(ds)>j+2 and all(d>0 and m%d==0 for d in ds)
        found.add(n);all_j[j]=all_j.get(j,0)+1
    output=dict(lower_exclusive=L,upper_inclusive=H,point_count=len(found),point_sha256=hashlib.sha256(POINTS.read_bytes()).hexdigest(),maximum_witness_shift=max(all_j))
    if require_cpu:
        wheel()
        classes=json.loads((HERE/'full-summary.json').read_text())
        expected=set()
        assert len(classes['rows'])==len(RS)
        for r in RS:
            first,last=bounds(r)
            path=HERE/f'full-{r}.txt'
            values=[int(t) for t in path.read_text().split()]
            assert all(first<=t<=last for t in values)
            expected.update(360360*r+B*t for t in values)
        assert expected==found and classes['rough']==len(found)
        output.update(total_parameters=classes['parameter_count'],cpu_matches_all_witnesses=True)
    (HERE/('end-to-end.json' if require_cpu else 'point-replay.json')).write_text(json.dumps(output,indent=2)+'\n',encoding='utf8')
    print(output)
if __name__=='__main__':verify('--full' in sys.argv)
