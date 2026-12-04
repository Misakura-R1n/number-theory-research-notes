from pathlib import Path
import json,subprocess,itertools,sys,time,os
from hashlib import sha256
root=Path(__file__).resolve().parent
seeds=[int(s,16) for s in (root/'../../erdos500-17/level-16.txt').read_text().splitlines()]
ts16=list(itertools.combinations(range(16),3));ps17=list(itertools.combinations(range(17),2))
ts18=list(itertools.combinations(range(18),3));index18={t:i for i,t in enumerate(ts18)}
known=set((root/'../closure405/round-000-parents-485.txt').read_text().splitlines())
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos500-graph-runtime'))
import igraph
def canon(H):
    missing=[t for t in ts18 if t not in H]
    g=igraph.Graph(18+len(missing),[(v,18+i) for i,t in enumerate(missing) for v in t])
    p=g.canonical_permutation(color=[0]*18+[1]*len(missing))[:18]
    inv={v:i for i,v in enumerate(p)}
    return format(sum(1<<index18[tuple(sorted(inv[x] for x in t))] for t in H),'x')
def verify(fn):
    target=fn.with_suffix('.json')
    if target.exists():return
    seed,T=map(int,fn.stem.split('-'));lines=fn.read_text().splitlines()
    if len(lines)<2:return
    R=list(map(int,lines[0].split()[1:]));lab=list(map(int,lines[1].split()));assert len(lab)==136
    assert set(R)=={x for x in range(16) if not T>>x&1}
    H={t for j,t in enumerate(ts16) if seeds[seed]>>j&1}
    for label,x in ((1,16),(2,17)):
        link=[p for p,v in zip(ps17,lab) if v&label];assert len(link)>=69 and all(p[1]<16 for p in link)
        H.update((*p,x) for p in link[:69])
    H.update((v,16,17) for v in R)
    assert len(H)==485 and all(any(t not in H for t in itertools.combinations(q,3)) for q in itertools.combinations(range(18),4))
    canonical=canon(H);raw=sum(1<<index18[t] for t in H)
    target.write_text(json.dumps(dict(seed=seed,complement=T,edges=485,candidate19=False,checked_foursets=3060,mask=format(raw,'x'),canonical=canonical,previously_excluded=canonical in known)),encoding='ascii')
    print('verified 18 parent',seed,T,'old' if canonical in known else 'NEW',flush=True)
def stage(tag,src,cap):
    dest=root/('stage12-'+tag);dest.mkdir(exist_ok=True)
    rec=dest/'records.tsv';left=dest/'pending.tsv'
    raw=rec.read_bytes() if rec.exists() else b''
    if raw and not raw.endswith(b'\n'):
        raw=raw[:raw.rfind(b'\n')+1];rec.write_bytes(raw)
    n=len(raw.splitlines());true_rows=sum(1 for s in src.open());assert n<=true_rows
    if n<true_rows:
        proc=subprocess.Popen([root/'full_pair138.exe',src,str(cap),left,rec,str(n)],cwd=root)
        while proc.poll() is None:
            for p in (root/'pair12-witness').glob('*.txt'):verify(p)
            time.sleep(12)
        assert proc.returncode==0
    for p in (root/'pair12-witness').glob('*.txt'):verify(p)
    counts=[0]*3;mass=0;un=[]
    with src.open() as inputs,rec.open() as records:
        for inp,line in itertools.zip_longest(inputs,records):
            assert inp and line
            a=list(map(int,inp.split()[:3]));r=list(map(int,line.split()));assert r[:3]==a and r[3] in (0,1,2)
            counts[r[3]]+=1;mass+=r[2]
            if r[3]==2:un.append(' '.join(map(str,a)))
    pend=dest/'retry.txt';pend.write_text(''.join(s+'\n' for s in un))
    report=dict(rows=true_rows,counts=counts,expanded=mass,sha256=sha256(rec.read_bytes()).hexdigest())
    (dest/'summary.json').write_text(json.dumps(report),encoding='ascii');print(tag,report,flush=True)
    return pend,counts
if __name__=='__main__':
    (root/'pair12-witness').mkdir(exist_ok=True)
    src=root/'s4-orbits.txt'
    for stageid,cap in [('first',180000),('retry',7000000),('last',2000000000)]:
        src,c=stage(stageid,src,cap)
        if not c[2]:break
