"""Search both 78-edge links at common degree 13 for the fresh 17-vertex cores."""
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys

base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base))
try:
    import igraph
except ModuleNotFoundError:
    import tempfile
    sys.path.insert(0, str(Path(tempfile.gettempdir()) / "erdos500-graph-runtime"))
    import igraph
import run13 as engine

def make_input(i,mask,path):
    ts=list(combinations(range(17),3))
    edges={t for idx,t in enumerate(ts) if mask>>idx&1}
    assert len(edges)==405
    missing=[t for t in ts if t not in edges]
    graph=igraph.Graph(17+len(missing),[(v,17+j) for j,t in enumerate(missing) for v in t])
    gens=[g[:17] for g in graph.automorphism_group(color=[0]*17+[1]*len(missing))]
    assert all({tuple(sorted(p[v] for v in t)) for t in edges}==edges for p in gens)
    seen=set();rows=[]
    for t in combinations(range(17),4):
        if t in seen:continue
        orb={t};stack=[t]
        while stack:
            q=stack.pop()
            for p in gens:
                z=tuple(sorted(p[v] for v in q))
                if z not in orb:orb.add(z);stack.append(z)
        assert not seen&orb;seen|=orb
        rows.append(f'{i} {sum(1<<v for v in t)} {len(orb)}\n')
    assert len(seen)==2380
    path.write_text(''.join(rows))
    return len(rows)
def main():
    root=engine.HERE/'new-12-c13-15';root.mkdir(exist_ok=True)
    engine.ROOT=root
    hs=set((base/'new405-trades/radius4-new.txt').read_text().splitlines())
    engine.SEEDS=sorted(hs)
    assert len(hs)==12
    (root/'cores.txt').write_text('\n'.join(engine.SEEDS)+'\n')
    inputs=root/'inputs';inputs.mkdir(exist_ok=True);src=inputs
    total=0
    for i,h in enumerate(engine.SEEDS):
        file=inputs/f'{i:04d}.txt'
        total+=make_input(i,int(h,16),file)
    hist=[];print('representatives',total,flush=True)
    for tag,budget in engine.STAGES:
        folder=root/tag;folder.mkdir(exist_ok=True);ids=sorted(int(s.stem) for s in src.glob('*.txt'))
        tot=Counter()
        with ThreadPoolExecutor(max_workers=3) as pool:
            for r in pool.map(lambda i:engine.one_seed(tag,budget,src,i),ids):
                if engine.STOP.is_set():return
                for key in ('rows','unsat','unresolved','expanded','nodes'):tot[key]+=r[key]
        hist.append(dict(stage=tag,**tot));engine.atomic_json(root/'stages.json',hist)
        print(hist[-1],flush=True)
        if not tot['unresolved']:break
        pending=folder/'pending';pending.mkdir(exist_ok=True)
        for i in ids:
            left=[' '.join(s.split()[:3]) for s in (folder/f'{i:04d}.tsv').read_text().splitlines() if int(s.split()[3])==2]
            if left:(pending/f'{i:04d}.txt').write_text('\n'.join(left)+'\n')
        src=pending
    assert sum(s['unsat'] for s in hist)==total and hist[-1]['unresolved']==0
    engine.atomic_json(root/'complete.json',dict(orbits=total,cores=len(hs),labelled=len(hs)*2380,stages=hist))
if __name__=='__main__':main()

