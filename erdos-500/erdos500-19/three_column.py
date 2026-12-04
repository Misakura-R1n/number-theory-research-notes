"""Construct Frohmader 2.1 in the unbalanced orders and check local strict improvements."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations,product
from pathlib import Path
import json
import sys

from local_trades import base, predicted, search
from trade_components import Catalogue


def patterns(n):
    k,remainder=divmod(n,3)
    assert remainder in (1,2)
    top=tuple((col,1,2*k) for col in range(remainder))
    counts=tuple(int(c<remainder) for c in range(3))
    def rows(level,counts,built):
        if level==0:
            yield built+tuple((col,0,0) for col in range(3))
            return
        for colors in product((0,1), repeat=3):
            if remainder==1 and level==k-1 and colors[1:]!=(1,1):
                continue
            up=tuple(a+b for a,b in zip(counts,colors))
            if remainder==1:
                allowed=up[2]<=up[1]<=up[0]<=up[2]+1
            else:
                allowed=up[2]<=up[0]<=up[1]<=up[2]+1
            if not allowed:continue
            for higher in ((0,) if len(set(colors))==1 else (0,1)):
                row=tuple((c,colors[c],2*level+int(colors[c]==higher)) for c in range(3))
                yield from rows(level-1,up,built+row)
    yield from rows(k-1,counts,top)


def template(n):
    # The vertex labels list full rows from the top down.
    cols=list(range(n%3))+list(range(3))*(n//3)
    entries=[]
    for i,t in enumerate(combinations(range(n),3)):
        a,b,c=t
        if cols[a]==cols[b]==cols[c]:entries.append((0,i,a,b))
        elif len({cols[a],cols[b],cols[c]})==3:entries.append((1,i,0,0))
        else:
            pair=sorted([v for v in t if sum(cols[u]==cols[v] for u in t)==2])
            lone=next(v for v in t if v not in pair)
            side=(cols[pair[0]]+1)%3==cols[lone]
            entries.append((2 if side else 3,i,pair[0],lone))
    return entries


def encode_pattern(built,ts):
    raw=0
    for kind,i,a,b in ts:
        if kind==1:allowed=True
        elif kind==0:allowed=built[a][1]!=built[b][1]
        else:
            direction=kind==2
            color,alt=built[a][1],built[b][1]
            allowed=color!=direction and not (built[a][2]<built[b][2] and alt==direction)
        if allowed:raw|=1<<i
    return raw


def make(n):
    folder=base/'local-trades';folder.mkdir(exist_ok=True)
    ts=template(n); cat=Catalogue(n)
    all_masks=set()
    for b in patterns(n):
        raw=encode_pattern(b,ts)
        assert raw.bit_count()==predicted(n)
        all_masks.add(raw)
    k,r=divmod(n,3)
    assert len(all_masks)==6**(k-1)//(2 if r==1 else 1)
    path=folder/f'frohmader-{n}.txt'
    path.write_text(''.join(f'{m:x}\n' for m in sorted(all_masks)),encoding='ascii')
    if n<=11:
        keys={cat.canon(m) for m in all_masks}
        assert len(keys)==len(all_masks)
        for m in all_masks:
            E=cat.as_set(m)
            assert all(any(t not in E for t in combinations(q,3)) for q in combinations(range(n),4))
    print(n,len(all_masks),predicted(n),flush=True)


def job(item):
    n,raw,budget=item
    cat=Catalogue(n)
    r=search(n,cat.as_set(raw),budget)
    return dict(parent=format(raw,'x'),**r)


def audit(n,budget,workers):
    folder=base/'local-trades'
    source=folder/f'frohmader-{n}.txt'
    target=folder/f'frohmader-{n}-d{budget}.jsonl'
    masks=[int(x,16) for x in source.read_text().split()]
    done=set()
    if target.exists():
        for line in target.read_text().splitlines():
            r=json.loads(line)
            assert not r['witness']
            done.add(int(r['parent'],16))
    todo=((n,m,budget) for m in masks if m not in done)
    with ProcessPoolExecutor(workers) as pool,target.open('a',encoding='utf8') as out:
        for i,r in enumerate(pool.map(job,todo,chunksize=8),len(done)+1):
            out.write(json.dumps(r)+'\n');out.flush()
            if r['witness']:raise RuntimeError('Validated counterexample')
            if i%500==0 or i==len(masks):print(i,len(masks),flush=True)


if __name__=='__main__':
    if sys.argv[1]=='make':
        for n in map(int,sys.argv[2:]):make(n)
    else:audit(*map(int,sys.argv[1:]))

