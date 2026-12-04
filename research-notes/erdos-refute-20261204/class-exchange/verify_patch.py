from pathlib import Path
from math import lcm
from sympy import isprime
import json,sys
import numpy as np
HERE=Path(__file__).resolve().parent
def load(p):return dict(tuple(map(int,s.split())) for s in p.read_text().splitlines())
def verify(tag):
    z=json.loads((HERE/f'{tag}.json').read_text())
    assert z['remaining']==0
    given=load(HERE.parent/z['source']);left=load(HERE/'thin-001.txt')
    target=z['target'];drop={target} if isinstance(target,int) else set(target)
    assert drop<=given.keys()&left.keys()
    right={m:r for m,r in given.items() if m not in drop}
    T=lcm(*given);L=T
    for q in z['chain']:L*=q
    abnormal=[x for x in range(T) if not any(x%m==a for m,a in right.items())]
    assert len(abnormal)==z['initial']
    fresh=dict(z['new_classes'])
    assert len(fresh)==len(z['new_classes']) and all(d>1 and 0<=r<d and isprime(2*d+1) and L%d==0 for d,r in fresh.items())
    assert not fresh.keys()&(left.keys()|given.keys())
    # Each vulnerable base residue is one arithmetic progression. Remove its covered
    # quotient residues with slices rather than expanding the whole common period.
    from math import gcd
    Q=L//T;points=0
    for x in abnormal:
        active=np.ones(Q,dtype=np.bool_)
        for d,r in fresh.items():
            g=gcd(d,T)
            if (r-x)%g:continue
            n=d//g
            k=((r-x)//g)*pow(T//g,-1,n)%n if n>1 else 0
            active[k::n]=False
        assert not active.any()
        points+=Q
    right.update(fresh);old=len(given.keys()&left.keys());new=len(right.keys()&left.keys())
    assert old-new==len(drop)
    (HERE/f'{tag}-half.txt').write_text(''.join(f'{m} {a}\n' for m,a in sorted(right.items())),encoding='ascii')
    report=dict(tag=tag,period=L,base=T,base_holes=len(abnormal),positions_checked=points,added=len(fresh),
                right=len(right),old_collisions=old,new_collisions=new,dropped=sorted(drop))
    (HERE/f'{tag}-audit.json').write_text(json.dumps(report,indent=2),encoding='utf8')
    print(report)
if __name__=='__main__':verify(sys.argv[1])
