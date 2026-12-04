"""Extend rich 17-point cores to 18 points, retaining all links at a fixed size."""
import ctypes
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import sys
from time import monotonic

from trade_components import Catalogue
from local_trades import base


cat17,cat18=Catalogue(17),Catalogue(18)
pair_ids=[(a,b,1<<cat18.index[a,b,17]) for a,b in combinations(range(17),2)]
folder=base/'project17'
call=ctypes.CFUNCTYPE(None,ctypes.POINTER(ctypes.c_uint))

@cache
def engine():
    f=ctypes.CDLL(str(base/'project17.dll')).enumerate18
    f.argtypes=[ctypes.c_int,ctypes.POINTER(ctypes.c_uint),ctypes.c_longlong,call]
    f.restype=ctypes.c_longlong
    return f

def enumerate_input(raw,total,limit):
    begin=monotonic();old=cat17.as_set(raw)
    assert len(old)==405
    table=(ctypes.c_uint*(17*17))()
    for a,b,c in old:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
            table[17*i+j]|=1<<k;table[17*j+i]|=1<<k
    core=cat18.encode(old);children=set();models=0;errors=[]
    @call
    def save(ptr):
        nonlocal models
        try:
            rows=ptr[:17]
            h=core | sum(bit for a,b,bit in pair_ids if rows[a]>>b&1)
            assert h.bit_count()==total
            if models==0:
                assert all((rows[a]>>b&1)==(rows[b]>>a&1) for a,b,_ in pair_ids)
                assert all(not ((rows[a]>>b)&(rows[a]>>c)&(rows[b]>>c)&1) for a,b,c in old)
            children.add(cat18.canon(h));models+=1
        except Exception as exc:errors.append(exc)
    nodes=engine()(total,table,limit,save)
    if errors:raise errors[0]
    return dict(source=format(raw,'x'),total=total,complete=nodes>=0,nodes=abs(nodes),models=models,
                seconds=round(monotonic()-begin,3),children=[format(x,'x') for x in sorted(children)])

def worker(args):
    i,raw,total,limit=args
    dst=folder/f'{total}-{i:04d}.json'
    if dst.exists():
        r=json.loads(dst.read_text())
        assert r['source']==format(raw,'x') and r['total']==total
        if r['complete']:return len(r['children']),r['models'],True
    r=enumerate_input(raw,total,limit)
    tmp=dst.with_suffix('.tmp');tmp.write_text(json.dumps(r),encoding='utf8');tmp.replace(dst)
    return len(r['children']),r['models'],r['complete']

if __name__=='__main__':
    folder.mkdir(exist_ok=True)
    total,lo,hi,workers,limit=map(int,sys.argv[1:])
    src=base/'high16-seeds/level-17-high16.txt'
    seeds=[int(s,16) for s in src.read_text().split()]
    assert len(seeds)==len(set(seeds))==1736
    pop=counts=classes=unknown=0
    with ProcessPoolExecutor(workers) as pool:
        jobs=((i,seeds[i],total,limit) for i in range(lo,min(hi,len(seeds))))
        for a,b,c in pool.map(worker,jobs,chunksize=1):
            pop+=1;classes+=a;counts+=b;unknown+=not c
            if pop%100==0:print('processed',pop,counts,unknown,flush=True)
    print(total,pop,counts,classes,unknown,flush=True)

