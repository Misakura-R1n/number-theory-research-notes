"""Produce a Lean proof of a finite distinct-modulus half-cover on all integers."""
from functools import cache
from math import gcd,lcm
from pathlib import Path
import sys

root=Path(__file__).resolve().parent


def generate(path,output):
    rows=[tuple(map(int,s.split())) for s in path.read_text().splitlines() if s.strip()]
    assert len(rows)==len({m for m,_ in rows}) and all(m>1 and 0<=a<m for m,a in rows)
    N=lcm(*(m for m,a in rows))
    factors=[p for p in range(2,N+1) if N%p==0 and all(p%d for d in range(2,int(p**.5)+1))]
    assert all(any(x%m==a for m,a in rows) for x in range(N))
    @cache
    def tree(r,d):
        leaf=next((i for i,(m,a) in enumerate(rows) if d%m==0 and r%m==a),None)
        if leaf is not None:return 1,None,leaf
        assert d<N
        candidates=[]
        for p in factors:
            if N%(p*d):continue
            cost=1+sum(tree(r+d*j,d*p)[0] for j in range(p))
            candidates.append((cost,p))
        cost,p=min(candidates)
        return cost,p,None
    cost,_,_=tree(0,1)
    moduli=','.join(str(m) for m,a in rows)
    residues=','.join(str(a) for m,a in rows)
    lines=[(root/'ParityCover.lean').read_text('utf8'),'namespace HalfCoverWitness','open ParityCover',
           f'def M : Fin {len(rows)} → ℕ := ![{moduli}]',f'def A : Fin {len(rows)} → ℤ := ![{residues}]']
    def emit(r,d):
        _,p,leaf=tree(r,d)
        label=f'node_{d}_{r}'
        if leaf is None:
            children=[emit(r+d*j,p*d) for j in range(p)]
        lines.append(f'private theorem {label} : ClassCover M A {r} {d} := by')
        if leaf is not None:
            lines.append(f'  exact classLeaf (⟨{leaf}, by decide⟩ : Fin {len(rows)}) (by decide) (by decide)')
        else:
            lines.extend([f'  apply classSplit (q := {p}) (by decide)','  intro j','  fin_cases j'])
            lines.extend(f'  · exact {name}' for name in children)
        return label
    main=emit(0,1)
    lines.extend(['theorem covers : Covers M A := by','  intro z',f'  simpa using {main} z',
                  'theorem distinct : Function.Injective M := by decide',
                  'theorem admissible : ∀ i, (2*M i+1).Prime ∧ 5 ≤ 2*M i+1 := by',
                  '  intro i','  fin_cases i <;> norm_num [M, Matrix.cons_val_zero, Matrix.cons_val_succ]',
                  'end HalfCoverWitness'])
    output.write_text('\n\n'.join(lines[:5])+'\n'+'\n'.join(lines[5:])+'\n',encoding='utf8')
    print('period',N,'moduli',len(rows),'tree nodes',cost,'bytes',output.stat().st_size)


if __name__=='__main__':generate(root/sys.argv[1],root/sys.argv[2])
