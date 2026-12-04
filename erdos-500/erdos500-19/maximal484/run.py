from concurrent.futures import ProcessPoolExecutor, as_completed
from functools import cache
from hashlib import sha256
from pathlib import Path
from itertools import combinations
from time import monotonic
import argparse, ctypes, json, sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
import project17 as ref
from trade_components import Catalogue

inputs=here.parent/'high16-seeds'/'level-17-high16.txt'
resultdir=here/'seeds'

@cache
def engine():
    fn=ctypes.CDLL(str(here/'maximal.dll')).maximal
    fn.argtypes=[ctypes.POINTER(ctypes.c_uint),ref.call]
    fn.restype=ctypes.c_longlong
    return fn

def raw_links(mask,compare):
    old=ref.cat17.as_set(mask)
    assert len(old)==405
    table=(ctypes.c_uint*289)()
    for t in old:
        for a,b in combinations(t,2):
            c=sum(t)-a-b
            table[17*a+b]|=1<<c;table[17*b+a]|=1<<c
    found=set();errors=[]
    def saturated(rows):
        return all(rows[a]>>b&1 or rows[a]&rows[b]&table[a*17+b] for a,b,_ in ref.pair_ids)
    @ref.call
    def collect(ptr):
        try:
            r=tuple(ptr[:17])
            assert sum(x.bit_count() for x in r)==158
            assert all((r[a]>>b&1)==(r[b]>>a&1) for a,b,_ in ref.pair_ids)
            assert all(not(r[a]>>b&r[a]>>c&r[b]>>c&1) for a,b,c in old)
            assert saturated(r) and r not in found
            found.add(r)
        except Exception as e:errors.append(e)
    nodes=engine()(table,collect)
    if errors:raise errors[0]
    if compare:
        expected=set()
        @ref.call
        def other(ptr):
            rows=tuple(ptr[:17])
            if saturated(rows):expected.add(rows)
        previous=ref.engine()(484,table,2**62,other)
        assert previous>0 and expected==found
    return nodes,found

def job(inp):
    i,raw,compare=inp
    f=resultdir/f'{i:04d}.json'
    if f.exists():
        r=json.loads(f.read_bytes())
        assert r['source']==f'{raw:x}' and r['complete']
        if not compare or r['compared_full_link_set']:return r['models'],len(r['children'])
    start=monotonic()
    nodes,links=raw_links(raw,compare)
    base18=ref.cat18.encode(ref.cat17.as_set(raw))
    children=sorted({ref.cat18.canon(base18|sum(bit for a,b,bit in ref.pair_ids if rows[a]>>b&1)) for rows in links})
    dig=sha256()
    for rows in sorted(links):
        for row in rows:dig.update(row.to_bytes(3,'little'))
    record=dict(seed=i,source=f'{raw:x}',complete=True,compared_full_link_set=compare,
                nodes=nodes,models=len(links),seconds=round(monotonic()-start,3),
                labelled_links_sha256=dig.hexdigest(),children=[f'{m:x}' for m in children])
    temp=f.with_suffix('.tmp');temp.write_text(json.dumps(record,separators=(',',':')),encoding='utf8');temp.replace(f)
    return len(links),len(children)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--workers',type=int,default=3)
    ap.add_argument('--seeds',nargs='*',type=int)
    ap.add_argument('--compare',action='store_true')
    args=ap.parse_args()
    masks=[int(s,16) for s in inputs.read_bytes().splitlines()]
    assert len(set(masks))==len(masks)==1736
    indices=args.seeds if args.seeds is not None else list(range(len(masks)))
    resultdir.mkdir(exist_ok=True)
    began=monotonic()
    with ProcessPoolExecutor(args.workers) as pool:
        jobs={pool.submit(job,(i,masks[i],args.compare)):i for i in indices}
        for count,done in enumerate(as_completed(jobs),1):
            hits,classes=done.result()
            if count%50==0 or len(indices)<20:
                print(count,jobs[done],hits,classes,round(monotonic()-began,2),flush=True)

if __name__=='__main__':main()
