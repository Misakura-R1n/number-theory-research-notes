"""Check integer coverage by explicitly lifting the uncovered residue sets. Standard library only."""
from argparse import ArgumentParser
from math import isqrt, lcm
from pathlib import Path


def prime(n):
    return n>=2 and all(n%q for q in range(2,isqrt(n)+1))


def verify(rows, ban):
    assert rows and len(rows)==len(dict(rows))
    assert all(m>1 and m not in ban and prime(2*m+1) and 0<=a<m for m,a in rows)
    period=lcm(*dict(rows))
    allowed=dict(rows)
    factors=[]
    tail=period
    q=2
    while q*q<=tail:
        while tail%q==0:
            factors.append(q)
            tail//=q
        q+=1
    if tail>1:factors.append(tail)
    L=1
    holes=[0]
    stages=[]
    while holes and factors:
        choices=[]
        for q in sorted(set(factors)):
            n=L*q
            new={m:a for m,a in allowed.items() if n%m==0}
            extended=(r+k*L for r in holes for k in range(q))
            left=[z for z in extended if all(z%m!=a for m,a in new.items())]
            choices.append((len(left),-len(new),q,new,left))
        _,_,q,new,holes=min(choices,key=lambda z:z[:3])
        factors.remove(q);L*=q
        for m in new:del allowed[m]
        stages.append((q,L,len(holes)))
    assert not holes,(period,L,holes[:3])
    print('verified',len(rows),'distinct half-moduli, period',period,'residual counts',stages,flush=True)
    return period


def read(path):
    return [tuple(map(int,s.split())) for s in path.read_text().splitlines() if s.strip()]


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('path',type=Path);p.add_argument('--ban',type=int,nargs='*',default=[])
    p.add_argument('--one-repeat',type=Path)
    args=p.parse_args()
    rows=read(args.path)
    verify(rows,set(args.ban))
    if args.one_repeat:
        assert 2 not in dict(rows)
        original=[(4,0),(4,2)]+[(2*m,2*a+1) for m,a in rows]
        assert len(original)==len(dict(original))+1
        args.one_repeat.write_text(''.join(f'{m} {a}\n' for m,a in original))
        print('original',len(original),'classes;',len(dict(original)),'distinct; only modulus 4 repeats')
