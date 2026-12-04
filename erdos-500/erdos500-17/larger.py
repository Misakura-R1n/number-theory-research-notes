"""Extend the complete 12-point deletion catalogue towards 16 and 17 vertices."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import ctypes
from functools import cache
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / 'erdos500-14'
sys.path.insert(0, str(PREVIOUS))
import ladder

TARGET = 406
ORDER = 17
threshold = {ORDER: TARGET}
for n in range(ORDER, 3, -1):
    threshold[n - 1] = (threshold[n] * (n - 3) + n - 1) // n
assert threshold[12] == 134 and all(ladder.required[i] == threshold[i] for i in range(3, 13))
assert threshold[16] == 335 and threshold[15] == 273


def compile_engine():
    src = (PREVIOUS / 'link_search.cpp').read_text(encoding='utf8')
    assert src.count('array<mask,14>') == 1 and 'mask triangles[14][14]' in src
    src = src.replace('array<mask,14>', 'array<mask,18>').replace('[14]', '[18]')
    destination = HERE / 'links17.cpp'
    destination.write_text(src, encoding='utf8')
    cmd = ['g++', '-O3', '-std=c++20', '-mpopcnt', '-fno-tree-vectorize', '-shared', '-static-libgcc',
           '-static-libstdc++', str(destination), '-o', str(HERE / 'links17.dll')]
    subprocess.run(cmd, check=True)


@cache
def engine():
    dll = ctypes.CDLL(str(HERE / 'links17.dll'))
    return dll


@cache
def parents(order):
    loc = PREVIOUS if order == 12 else HERE
    return tuple(int(s,16) for s in (loc/f'level-{order}.txt').read_text(encoding='ascii').split())


def fingerprint(path):
    return sha256(path.read_bytes()).hexdigest()


def slice_paths(order, left, right):
    prefix = f'order-{order}/parents-{left:06}-{right:06}'
    return HERE/(prefix+'.json'), HERE/(prefix+'.txt')


def compute_slice(task):
    order,left,right,input_hash = task
    meta, dest = slice_paths(order,left,right)
    if meta.exists() and dest.exists():
        old = json.loads(meta.read_text(encoding='utf8'))
        if old.get('input_sha256') == input_hash and old.get('output_sha256') == fingerprint(dest):
            return old
    ladder.library = engine
    distinct = set()
    count = 0
    started = time.monotonic()
    for parent in parents(order-1)[left:right]:
        es = ladder.triples(order-1, parent)
        degrees = [sum(v in tri for tri in es) for v in range(order-1)]
        lower = threshold[order]
        upper = order*len(es)//(order-3)
        # The three proven upper bounds come from the independent 3..14
        # catalogue and its deletion consequence. At order 16, any example
        # above 336 yields one with exactly 336 edges by discarding extras.
        caps = {13:174,14:220,15:275,16:336}
        if order in caps:
            upper = min(upper,caps[order])
        if order == ORDER:
            upper = min(upper,TARGET)
        method = os.getenv('TURAN_ROW_ENGINE', '')
        if method == 'legacy':
            import fast_links
            prepared = fast_links.prepare(order-1,es,degrees)
        for size in range(upper,lower-1,-1):
            degree = size-len(es)
            if degree < 0 or degree > (order-1)*(order-2)//2:
                continue
            if method == 'orbit':
                from row_adapter17 import weighted_links
                choices = weighted_links(order,es,degrees,degree)
                outputs = {key for key, _ in choices}
                k = sum(weight for _, weight in choices)
            elif method == 'legacy':
                outputs,k = fast_links.generate(order,es,degrees,degree,prepared)
            else:
                outputs = ladder.native_links(order,es,degrees,degree)
                k = len(outputs)
            distinct.update(outputs)
            count += k
            if outputs and (order,size) in ((16,336),(17,406)):
                from certificate import encode
                from itertools import combinations
                witness=ladder.triples(order,min(outputs))
                witness_edges=set(witness)
                assert len(witness_edges)==size and all(any(t not in witness_edges for t in combinations(q,3))
                    for q in combinations(range(order),4))
                result=HERE/f'witness-{order}-{left}-{right}.json'
                result.write_text(json.dumps(dict(n=order,edges=witness,mask=str(encode(order,witness)))),
                                  encoding='utf8')
                raise RuntimeError(f'Validated counterexample at {result}')
    atomic = dest.with_suffix('.tmp')
    atomic.write_text(''.join(f'{x:x}\n' for x in sorted(distinct)),encoding='ascii')
    atomic.replace(dest)
    record = dict(order=order,left=left,right=right,input_sha256=input_hash,
                  outputs=len(distinct),models=count,output_sha256=fingerprint(dest),
                  seconds=round(time.monotonic()-started,2))
    tempmeta=meta.with_suffix('.tmpmeta')
    tempmeta.write_text(json.dumps(record)+'\n',encoding='utf8')
    tempmeta.replace(meta)
    return record


def stage(order, workers, batch):
    if order < 13 or order > ORDER:
        raise ValueError(order)
    n=len(parents(order-1))
    src=(PREVIOUS if order==13 else HERE)/f'level-{order-1}.txt'
    h=fingerprint(src)
    folder=HERE/f'order-{order}'
    folder.mkdir(exist_ok=True)
    t0=time.monotonic()
    intervals=[(order,i,min(i+batch,n),h) for i in range(0,n,batch)]
    seen=set()
    count=0
    done=0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futures=[pool.submit(compute_slice,task) for task in intervals]
        for f in as_completed(futures):
            result=f.result()
            _,path=slice_paths(order,result['left'],result['right'])
            seen.update(int(s,16) for s in path.read_text(encoding='ascii').split())
            count+=result['models']
            done+=result['right']-result['left']
            if done==n or (done//500) != ((done-result['right']+result['left'])//500):
                print(order,done,n,len(seen),int(time.monotonic()-t0),flush=True)
    path=HERE/f'level-{order}.txt'
    path.write_text(''.join(f'{x:x}\n' for x in sorted(seen)),encoding='ascii')
    record=dict(n=order, threshold=threshold[order], parents=n, input_sha256=h, classes=len(seen),
                counts=dict(sorted(Counter(x.bit_count() for x in seen).items())),
                models=count, sha256=fingerprint(path),seconds=round(time.monotonic()-t0,2))
    (HERE/f'level-{order}.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
    print(record,flush=True)


if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('first',type=int)
    args.add_argument('last',type=int)
    args.add_argument('--workers',type=int,default=3)
    args.add_argument('--batch',type=int,default=16)
    args.add_argument('--compile',action='store_true')
    opt=args.parse_args()
    if opt.compile:
        compile_engine()
    for size in range(opt.first,opt.last+1):
        stage(size,opt.workers,opt.batch)

