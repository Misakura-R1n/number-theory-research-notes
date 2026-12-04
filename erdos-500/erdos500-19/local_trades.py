"""Search for strict finite improvements of a tetrahedron-free construction at any order.

The old faces in the obstructions of a fixed new face are disjoint across
fourth vertices. This permits complete branching with a small deletion budget.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import sys
from time import monotonic

base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'fixed-extremal-18'))
from build_kostochka import present


def predicted(n):
    a,b,c=n//3,(n+1)//3,(n+2)//3
    return a*b*c+a*(a-1)//2*b+b*(b-1)//2*c+c*(c-1)//2*a


def seed(colors,remove):
    n=3*len(colors)
    allv=range(n)
    E={t for t in combinations(allv,3) if present(t,colors)}
    assert len(E)==predicted(n)
    if remove==0:drop=()
    elif remove==1:drop=(0,)
    else:
        assert remove==2
        target=predicted(n)-predicted(n-2)
        drop=next(p for p in combinations(allv,2) if sum(a in p or b in p or c in p for a,b,c in E)==target)
    keep={v:i for i,v in enumerate(v for v in allv if v not in drop)}
    H={tuple(keep[v] for v in t) for t in E if all(v in keep for v in t)}
    assert len(H)==predicted(n-remove)
    return n-remove,H


def search(n,H,budget,on_equal=None):
    faces=list(combinations(range(n),3))
    ids={t:i for i,t in enumerate(faces)}
    singleton=[[] for t in faces]
    possible=[]
    for q in combinations(range(n),4):
        old=tuple(ids[t] for t in combinations(q,3) if t in H)
        new=tuple(ids[t] for t in combinations(q,3) if t not in H)
        assert new
        if len(new)==1:singleton[new[0]].append(old)
        possible.append((old,new))
    candidates={i for i,t in enumerate(faces) if t not in H and len(singleton[i])<=budget}
    candidates=sorted(candidates,key=lambda i:(len(singleton[i]),i))
    positions={t:i for i,t in enumerate(candidates)}
    rules=[[] for t in candidates]
    for old,new in possible:
        if any(t not in positions for t in new):continue
        selected=sum(1<<positions[t] for t in new)
        oldmask=sum(1<<t for t in old)
        for t in new:
            j=positions[t]
            rules[j].append((selected^(1<<j),oldmask))
    nodes=0
    def descend(begin,added,removed):
        nonlocal nodes
        nodes+=1
        d=removed.bit_count()
        if on_equal is not None and d and added.bit_count()==d:
            additions=sum(1<<candidates[j] for j in bit_indices(added))
            on_equal(additions,removed)
        if added.bit_count()>d:
            final=(H-{faces[i] for i in bit_indices(removed)})|{faces[candidates[i]] for i in bit_indices(added)}
            assert len(final)>len(H)
            assert all(any(t not in final for t in combinations(q,3)) for q in combinations(range(n),4))
            return sorted(final)
        for j in range(begin,len(candidates)):
            unmet=[]
            for other,oldmask in rules[j]:
                if other & ~added or oldmask & removed:continue
                if not oldmask:break
                unmet.append(oldmask)
                if len(unmet)>budget-d:break
            else:
                repairs=[0]
                for clause in unmet:
                    repairs=[r|(1<<i) for r in repairs for i in bit_indices(clause)]
                for r in repairs:
                    win=descend(j+1,added|(1<<j),removed|r)
                    if win:return win
        return None
    witness=descend(0,0,0)
    return dict(n=n,edges=len(H),budget=budget,candidates=len(candidates),nodes=nodes,
                blocker_counts=dict(Counter(len(singleton[i]) for i in candidates)),witness=witness)


def bit_indices(mask):
    while mask:
        low=mask&-mask
        yield low.bit_length()-1
        mask^=low


def controls():
    from random import Random
    rng=Random(518833)
    for n in (5,6):
        ts=list(combinations(range(n),3))
        for _ in range(16):
            rng.shuffle(ts)
            H=set()
            for t in ts:
                if rng.randrange(4)==0:continue
                P=H|{t}
                if all(any(f not in P for f in combinations(q,3)) for q in combinations(range(n),4)):H=P
            for budget in (0,1,2):
                witness=search(n,H,budget)['witness']
                missing=set(ts)-H
                expected=False
                for d in range(budget+1):
                    for drop in combinations(H,d):
                        P=H-set(drop)
                        for add in combinations(missing,d+1):
                            G=P|set(add)
                            if all(any(f not in G for f in combinations(q,3)) for q in combinations(range(n),4)):
                                expected=True;break
                        if expected:break
                    if expected:break
                assert (witness is not None)==expected
    print('96 direct subset checks passed',flush=True)


if __name__=='__main__':
    if sys.argv[1]=='controls':controls()
    else:
        k,which,remove,budget=map(int,sys.argv[1:])
        colors='R'+format(which,f'0{k-2}b').replace('0','R').replace('1','B')+'R'
        assert len(colors)==k
        start=monotonic()
        n,H=seed(colors,remove)
        report=search(n,H,budget)
        report.update(colors=colors,remove=remove,seconds=round(monotonic()-start,2))
        out=base/'local-trades'
        out.mkdir(exist_ok=True)
        (out/f'k{k}-color{which}-drop{remove}-d{budget}.json').write_text(json.dumps(report),encoding='utf8')
        print({k:v for k,v in report.items() if k!='witness'},'improvement',report['witness'] is not None,flush=True)

