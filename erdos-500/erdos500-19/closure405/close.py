"""Closure under all indicated 405-deletions and 484-maximal/485/486 extensions."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import monotonic
import argparse
import json
import sqlite3
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'maximal484'))
import run as maximal
from run import ref

RICH=ROOT/'high16-seeds'/'level-17-high16.txt'
FIRST=ROOT/'maximal484'/'other-405-deletions.txt'
OLD484=ROOT/'maximal484'/'level-18-maximal484-high16.txt'
T18=ref.cat18.faces
DELETE=[[0 if v in t else 1<<ref.cat17.index[tuple(i-(i>v) for i in t)] for t in T18] for v in range(18)]

def read_masks(p):
    return [line.decode('ascii') for line in p.read_bytes().splitlines()]

def write_masks(path,values):
    masks=sorted(set(values),key=lambda x:int(x,16))
    data=b''.join(x.encode('ascii')+b'\n' for x in masks)
    tmp=path.with_suffix('.tmp');tmp.write_bytes(data);tmp.replace(path)
    return len(masks),sha256(data).hexdigest()

def expand(item):
    s=item[0]
    m=int(s,16)
    old=ref.cat18.encode(ref.cat17.as_set(m))
    nodes,links=maximal.raw_links(m,False)
    children={ref.cat18.canon(old|sum(bit for a,b,bit in ref.pair_ids if r[a]>>b&1)) for r in links}
    results=[(484,nodes,len(links),[f'{c:x}' for c in sorted(children)])]
    for total in (485,486):
        r=ref.enumerate_input(m,total,2**62)
        assert r['complete'] and r['total']==total and r['source']==s
        results.append((total,r['nodes'],r['models'],r['children']))
    return s,results

def reverse(item):
    raw,total=item
    mask=int(raw,16)
    assert mask.bit_count()==total and 484<=total<=486
    selected=[i for i in range(len(T18)) if mask>>i&1]
    d=[0]*18;through=[[0]*18 for _ in range(18)]
    for i in selected:
        a,b,c=T18[i]
        d[a]+=1;d[b]+=1;d[c]+=1
        through[a][b]|=1<<c;through[a][c]|=1<<b;through[b][c]|=1<<a
    for i,(a,b,c) in enumerate(T18):
        blocker=through[a][b]&through[a][c]&through[b][c]
        if mask>>i&1:assert not blocker
        elif total==484:assert blocker
    rows={}
    for v,deg in enumerate(d):
        if deg!=total-405:continue
        sub=sum(DELETE[v][i] for i in selected)
        assert sub.bit_count()==405
        c=f'{ref.cat17.canon(sub):x}'
        rows[c]=rows.get(c,0)+1
    assert rows
    return raw,rows

def initialise(db):
    db.executescript("""
        CREATE TABLE IF NOT EXISTS seed(mask TEXT PRIMARY KEY,level INTEGER NOT NULL,done INTEGER NOT NULL) WITHOUT ROWID;
        CREATE TABLE IF NOT EXISTS parent(mask TEXT PRIMARY KEY,total INTEGER NOT NULL,level INTEGER NOT NULL,done INTEGER NOT NULL) WITHOUT ROWID;
        CREATE TABLE IF NOT EXISTS incidence(seed TEXT NOT NULL,parent TEXT NOT NULL,multiplicity INTEGER,PRIMARY KEY(seed,parent)) WITHOUT ROWID;
        CREATE TABLE IF NOT EXISTS forward(seed TEXT NOT NULL,total INTEGER NOT NULL,nodes INTEGER,models INTEGER,classes INTEGER,PRIMARY KEY(seed,total)) WITHOUT ROWID;
        CREATE INDEX IF NOT EXISTS pi ON parent(level,done);
        CREATE INDEX IF NOT EXISTS si ON seed(level,done);
        CREATE TABLE IF NOT EXISTS config(k TEXT PRIMARY KEY, value TEXT);
    """)
    if db.execute("SELECT value FROM config WHERE k='initialised'").fetchone():return
    seeds=read_masks(RICH);initial=read_masks(FIRST);parents=read_masks(OLD484)
    assert len(seeds)==1736 and len(initial)==173 and len(parents)==10156
    assert not set(seeds).intersection(initial)
    with db:
        db.executemany('INSERT INTO seed VALUES(?,0,1)',[(s,) for s in seeds])
        db.executemany('INSERT INTO seed VALUES(?,1,0)',[(s,) for s in initial])
        db.executemany('INSERT INTO parent VALUES(?,484,0,0)',[(s,) for s in parents])
        for total in (484,485,486):
            for i,s in enumerate(seeds):
                path=(ROOT/'maximal484'/'seeds'/f'{i:04d}.json') if total==484 else (ROOT/'project17'/f'{total}-{i:04d}.json')
                r=json.loads(path.read_bytes())
                assert r['source']==s and r['complete']
                cc=r['children']
                if total!=484:
                    db.executemany('INSERT OR IGNORE INTO parent VALUES(?,?,0,0)',[(c,total) for c in cc])
                db.executemany('INSERT INTO incidence VALUES(?,?,NULL)',[(s,c) for c in cc])
                db.execute('INSERT INTO forward VALUES(?,?,?,?,?)',(s,total,r['nodes'],r['models'],len(cc)))
        db.execute("INSERT INTO config VALUES('initialised','1')")
    print('base',db.execute('SELECT total,count(*) FROM parent GROUP BY total').fetchall(),flush=True)

def step_reverse(db,pool,r):
    todo=db.execute('SELECT mask,total FROM parent WHERE level=? AND done=0 ORDER BY mask',(r,)).fetchall()
    begin=monotonic()
    for j,(p,ss) in enumerate(pool.map(reverse,todo,chunksize=12),1):
        with db:
            for s,mult in ss.items():
                db.execute('INSERT OR IGNORE INTO seed VALUES(?,?,0)',(s,r+1))
                db.execute('INSERT INTO incidence VALUES(?,?,?) ON CONFLICT(seed,parent) DO UPDATE SET multiplicity=excluded.multiplicity',(s,p,mult))
            db.execute('UPDATE parent SET done=1 WHERE mask=?',(p,))
        if j%1000==0:print('reverse',r,j,len(todo),round(monotonic()-begin,1),flush=True)

def step_forward(db,pool,r):
    todo=db.execute('SELECT mask FROM seed WHERE level=? AND done=0 ORDER BY mask',(r,)).fetchall()
    begin=monotonic()
    for j,(s,rs) in enumerate(pool.map(expand,todo,chunksize=1),1):
        with db:
            for total,nodes,models,cc in rs:
                db.execute('INSERT INTO forward VALUES(?,?,?,?,?)',(s,total,nodes,models,len(cc)))
                db.executemany('INSERT OR IGNORE INTO parent VALUES(?,?,?,0)',[(p,total,r) for p in cc])
                db.executemany('INSERT OR IGNORE INTO incidence VALUES(?,?,NULL)',[(s,p) for p in cc])
            db.execute('UPDATE seed SET done=1 WHERE mask=?',(s,))
        if j%100==0:print('forward',r,j,len(todo),round(monotonic()-begin,1),flush=True)

def save_round(db,r):
    arc={}
    for t in (484,485,486):
        rows=db.execute('SELECT mask FROM parent WHERE level=? AND total=?',(r,t))
        cnt,h=write_masks(HERE/f'round-{r:03d}-parents-{t}.txt',(i[0] for i in rows))
        arc[t]={'count':cnt,'sha256':h}
    rows=db.execute('SELECT mask FROM seed WHERE level=?',(r+1,))
    cnt,h=write_masks(HERE/f'round-{r:03d}-new-seeds.txt',(i[0] for i in rows))
    report=dict(round=r,expanded_seeds=db.execute('SELECT count(*) FROM seed WHERE level=?',(r,)).fetchone()[0],parents=arc,
                next_seeds=cnt,seed_sha256=h)
    path=HERE/f'round-{r:03d}.json';tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(report,indent=2),encoding='utf8');tmp.replace(path)
    print('ROUND',r,report['expanded_seeds'],{t:x['count'] for t,x in arc.items()},cnt,flush=True)
    return cnt

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--workers',type=int,default=3)
    args=ap.parse_args()
    db=sqlite3.connect(HERE/'closure.sqlite',timeout=90)
    db.execute('PRAGMA journal_mode=WAL');db.execute('PRAGMA synchronous=NORMAL')
    initialise(db)
    r=0
    with ProcessPoolExecutor(args.workers) as pool:
        while True:
            if r:step_forward(db,pool,r)
            step_reverse(db,pool,r)
            assert db.execute('SELECT count(*) FROM incidence WHERE multiplicity IS NULL').fetchone()[0]==0
            new=save_round(db,r)
            if not new:break
            r+=1
    assert db.execute('SELECT count(*) FROM seed WHERE done=0').fetchone()[0]==0
    assert db.execute('SELECT count(*) FROM parent WHERE done=0').fetchone()[0]==0
    print('closed',r,db.execute('SELECT count(*) FROM seed').fetchone(),db.execute('SELECT total,count(*) FROM parent GROUP BY total').fetchall(),flush=True)
if __name__=='__main__':main()
