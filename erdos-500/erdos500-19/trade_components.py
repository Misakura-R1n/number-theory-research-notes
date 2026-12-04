"""Follow equal-size trades, looking for a strict improvement at every new representative."""
from functools import lru_cache
from itertools import combinations
import json
import random
import sqlite3
import sys
from time import monotonic

from local_trades import base, bit_indices, predicted, search, seed
from build_kostochka import igraph


class Catalogue:
    def __init__(self,n):
        self.n=n
        self.faces=list(combinations(range(n),3))
        self.index={p:i for i,p in enumerate(self.faces)}

    def as_set(self,raw):
        return {self.faces[i] for i in bit_indices(raw)}

    def encode(self,es):
        return sum(1<<self.index[t] for t in es)

    @lru_cache(maxsize=10000)
    def canon(self,raw):
        missing=[t for i,t in enumerate(self.faces) if not raw>>i&1]
        n=self.n
        graph=igraph.Graph(n+len(missing),[(v,n+i) for i,t in enumerate(missing) for v in t])
        perm=graph.canonical_permutation(color=[0]*n+[1]*len(missing))[:n]
        inv={v:i for i,v in enumerate(perm)}
        assert set(inv)==set(range(n))
        return self.encode(tuple(sorted(inv[v] for v in self.faces[i])) for i in bit_indices(raw))


def controls():
    rng=random.Random(1872)
    for n in (5,6):
        cat=Catalogue(n)
        for k in range(18):
            order=cat.faces[:]
            rng.shuffle(order)
            H=set()
            for t in order:
                trial=H|{t}
                if all(any(u not in trial for u in combinations(q,3)) for q in combinations(range(n),4)):
                    H=trial
            mask=cat.encode(H)
            p=list(range(n));rng.shuffle(p)
            shuffled=cat.encode(tuple(sorted(p[v] for v in t)) for t in H)
            assert cat.canon(mask)==cat.canon(shuffled)
            seen=set()
            got=search(n,H,1,lambda a,d:seen.add((mask & ~d)|a))
            if not got['witness']:
                brute=set()
                for old in H:
                    for new in set(order)-H:
                        trial=(H-{old})|{new}
                        if all(any(t not in trial for t in combinations(q,3)) for q in combinations(range(n),4)):
                            brute.add(cat.encode(trial))
                assert seen==brute
    print('36 relabelings and maximal-parent exchanges checked')

def run(n,budget,limit,full=False):
    folder=base/'local-trades'
    folder.mkdir(exist_ok=True)
    database=sqlite3.connect(folder/f'components-n{n}-budget{budget}.sqlite')
    database.execute('create table if not exists parents (mask text primary key, origin text, processed integer default 0, neighbors integer, nodes integer)')
    cat=Catalogue(n);steps=0;st=monotonic()
    k=(n+2)//3
    if full:
        for line in (folder/f'frohmader-{n}.txt').read_text().splitlines():
            mask=cat.canon(int(line,16))
            database.execute('insert or ignore into parents (mask,origin) values (?,?)',(format(mask,'x'),'published family'))
    else:
        for word in range(1<<(k-2)):
            colors='R'+format(word,f'0{k-2}b').replace('0','R').replace('1','B')+'R'
            nn,H=seed(colors,3*k-n);assert nn==n
            mask=cat.canon(cat.encode(H))
            database.execute('insert or ignore into parents (mask,origin) values (?,?)',(format(mask,'x'),'seed-'+colors))
    database.commit()
    while steps<limit:
        nextrow=database.execute('select mask from parents where processed=0 order by rowid limit 1').fetchone()
        if nextrow is None:break
        name=nextrow[0];raw=int(name,16)
        assert raw.bit_count()==predicted(n)
        seen=set()
        outcome=search(n,cat.as_set(raw),budget,lambda a,d:seen.add((raw & ~d)|a))
        if outcome['witness']:
            (folder/f'complete-counterexample-{n}.json').write_text(json.dumps(outcome),encoding='utf8')
            raise RuntimeError('Validated strict improvement')
        keys={format(cat.canon(m),'x') for m in seen}
        database.executemany('insert or ignore into parents (mask,origin) values (?,?)',((m,name) for m in keys))
        database.execute('update parents set processed=1,neighbors=?,nodes=? where mask=?',
                         (len(keys),outcome['nodes'],name))
        database.commit()
        steps+=1
        if steps%100==0:print(steps,round(monotonic()-st,1),flush=True)
    total,processed=database.execute('select count(*),sum(processed) from parents').fetchone()
    database.close()
    print('n',n,'budget',budget,'catalogue',total,'processed',processed,'closed',total==processed,flush=True)


if __name__=='__main__':
    if sys.argv[1]=='controls':controls()
    else:run(*map(int,sys.argv[1:]))

