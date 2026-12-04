"""Resume the independent 19-point search by seed and ordered orbit. All outputs stay private."""
from __future__ import annotations
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,as_completed
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from time import monotonic,sleep
from threading import Event,Lock
import argparse,json,msvcrt,os,subprocess,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE/'full-c13'
SEEDS=(HERE/'seeds17.txt').read_text().splitlines()
STAGES=[('initial',150000),('retry-3m',3000000),('retry-100m',100000000),('unbounded',10**15)]
STOP=Event()
RUN_LOCK=Lock()
CHILDREN=set()
def atomic_json(path,data):
    p=path.with_suffix('.tmp');p.write_text(json.dumps(data,separators=(',',':')),encoding='utf8');p.replace(path)
def digest(path):return sha256(path.read_bytes()).hexdigest()
def name(i):return f'{i:04d}'
def prepare():
    ROOT.mkdir(exist_ok=True);base=ROOT/'inputs';base.mkdir(exist_ok=True)
    manifest=ROOT/'inputs.json'
    hashes={p:digest(HERE/p) for p in ['seeds17.txt','orbits13.txt','generators.txt','enumerate13.cpp','csp_seed.hpp','enumerate13.exe']}
    if manifest.is_file():
        m=json.loads(manifest.read_text());assert m['hashes']==hashes
        return
    counts=Counter();expanded=Counter();last=-1;f=None
    try:
        with (HERE/'orbits13.txt').open() as source:
            for line in source:
                i,t,m=map(int,line.split());assert i>=last and t.bit_count()==4 and m>0
                if i!=last:
                    if f:f.close()
                    f=(base/(name(i)+'.txt')).open('w');last=i
                f.write(line);counts[i]+=1;expanded[i]+=m
    finally:
        if f:f.close()
    assert len(counts)==len(SEEDS)==1909 and sum(counts.values())==1475131 and all(v==2380 for v in expanded.values())
    atomic_json(manifest,dict(hashes=hashes,representatives=sum(counts.values()),expanded=sum(expanded.values()),counts=counts))
def read_prefix(path,input_data,budget,repair=False):
    if not path.exists():return []
    raw=path.read_bytes()
    if raw and not raw.endswith(b'\n'):
        if not repair:raise RuntimeError(f'partial record in {path}')
        raw=raw[:raw.rfind(b'\n')+1];path.write_bytes(raw)
    rows=[list(map(int,line.split())) for line in raw.splitlines()]
    assert len(rows)<=len(input_data)
    for source,row in zip(input_data,rows):
        assert len(row)==9 and row[:3]==source and row[3] in (0,1,2) and row[4]==budget and row[5]>0
        assert (row[3]==2)==(row[5]>budget)
    return rows
def verify_candidate(seed,T,path):
    from itertools import combinations
    mask=int(SEEDS[seed],16);triples=list(combinations(range(17),3));pairs=list(combinations(range(17),2))
    lines=path.read_text().splitlines();R=list(map(int,lines[0].split()[1:]));labels=list(map(int,lines[1].split()))
    assert set(R)=={i for i in range(17) if not T>>i&1} and len(labels)==len(pairs)
    H={t for j,t in enumerate(triples) if mask>>j&1};assert len(H)==405
    for layer,v in ((1,17),(2,18)):
        link=[p for p,c in zip(pairs,labels) if c&layer];assert len(link)>=78
        H.update((*p,v) for p in link[:78])
    H.update((i,17,18) for i in R)
    assert len(H)==574 and all(any(t not in H for t in combinations(q,3)) for q in combinations(range(19),4))
    atomic_json(ROOT/'counterexample-574.json',dict(seed=seed,T=T,edges=sorted(H),all_foursets_checked=3876))
def one_seed(stage,budget,src,i):
    folder=ROOT/stage;stem=name(i);inp=src/(stem+'.txt')
    data=[list(map(int,line.split())) for line in inp.read_text().splitlines()]
    rec=folder/(stem+'.tsv');receipt=folder/(stem+'.json')
    if receipt.exists():
        m=json.loads(receipt.read_text());assert m['sha256']==digest(rec) and m['rows']==len(data);return m
    rows=read_prefix(rec,data,budget,repair=True)
    pending=next((r for r in rows if r[3]==1),None)
    if not pending and len(rows)<len(data) and not STOP.is_set():
        args=[str(HERE/'enumerate13.exe'),SEEDS[i],str(inp),str(len(rows)),str(budget),str(rec),str(folder/'candidate')]
        with RUN_LOCK:
            if STOP.is_set():return None
            worker=subprocess.Popen(args,cwd=HERE,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
            CHILDREN.add(worker)
        _,stderr=worker.communicate()
        with RUN_LOCK:CHILDREN.discard(worker)
        if STOP.is_set():return None
        if worker.returncode not in (0,10):raise RuntimeError((i,worker.returncode,stderr[-1000:]))
        rows=read_prefix(rec,data,budget)
        pending=next((r for r in rows if r[3]==1),None)
    if pending:
        verify_candidate(i,pending[1],folder/f'candidate-{i}-{pending[1]}.txt')
        STOP.set()
        with RUN_LOCK:
            for worker in CHILDREN:worker.terminate()
        return None
    if STOP.is_set():return None
    assert len(rows)==len(data)
    out=dict(seed=i,rows=len(rows),unsat=sum(r[3]==0 for r in rows),unresolved=sum(r[3]==2 for r in rows),expanded=sum(r[2] for r in rows),nodes=sum(r[5] for r in rows),sha256=digest(rec))
    atomic_json(receipt,out);return out
def run(workers):
    prepare();src=ROOT/'inputs';aggregate=[]
    for stage,budget in STAGES:
        folder=ROOT/stage;folder.mkdir(exist_ok=True)
        ids=sorted(int(p.stem) for p in src.glob('*.txt'));counts=Counter();t0=monotonic()
        with ThreadPoolExecutor(max_workers=workers) as executor:
            futures=[executor.submit(one_seed,stage,budget,src,i) for i in ids]
            for f in as_completed(futures):
                r=f.result()
                if STOP.is_set():return
                for k in ['rows','unsat','unresolved','expanded','nodes']:counts[k]+=r[k]
                counts['seeds']+=1
                if counts['seeds']%10==0:
                    atomic_json(ROOT/'progress.json',dict(stage=stage,workers=workers,completed=counts,seconds=round(monotonic()-t0,1)))
                if counts['seeds']%100==0:print(stage,dict(counts),flush=True)
        aggregate.append(dict(stage=stage,**counts));atomic_json(ROOT/'stages.json',aggregate)
        if not counts['unresolved']:break
        pending=folder/'pending';pending.mkdir(exist_ok=True)
        for i in ids:
            left=[' '.join(line.split()[:3]) for line in (folder/(name(i)+'.tsv')).read_text().splitlines() if int(line.split()[3])==2]
            if left:(pending/(name(i)+'.txt')).write_text('\n'.join(left)+'\n',encoding='ascii')
        src=pending
    assert aggregate[-1]['unresolved']==0 and sum(s['unsat'] for s in aggregate)==1475131
    atomic_json(ROOT/'complete.json',dict(representatives=1475131,expanded=1909*2380,stages=aggregate))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--workers',type=int,default=3);args=a.parse_args()
    ROOT.mkdir(exist_ok=True)
    with (ROOT/'controller.lock').open('a+b') as lock:
        if not lock.tell():lock.write(b'1');lock.flush()
        lock.seek(0);msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
        run(args.workers)
