"""Test attainable 18-point cores from the 17-point seed projection for a 574-edge extension."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import subprocess
from time import monotonic

from nearby_links import base, canon, edges, models, write_input
from two_new_triples import index, triples


folder=base/'project17-terminations'
blocks=[[] for t in triples]
for q in combinations(range(18),4):
    bits=[index[t] for t in combinations(q,3)]
    mask=sum(1<<i for i in bits)
    for i in bits:blocks[i].append(mask^(1<<i))


def saturate(raw):
    initial=raw
    for i,clauses in enumerate(blocks):
        if raw>>i&1:continue
        if all(raw&c!=c for c in clauses):
            raw|=1<<i
    assert raw.bit_count()<=486
    return canon(raw),raw^initial


def solve(mask):
    name=sha256(format(mask,'x').encode()).hexdigest()
    dest=folder/f'{name}.json'
    if dest.exists():
        r=json.loads(dest.read_text())
        assert r['mask']==format(mask,'x')
        if r['answer']!='UNKNOWN':return r['answer']
    inp=folder/f'{name}.txt'
    write_input(mask,inp)
    start=monotonic()
    result=subprocess.check_output([str(base/'general_pivot.exe'),str(inp),'574','5000000000'],text=True).splitlines()
    answer,classes,nodes=result[0].split()
    r=dict(mask=format(mask,'x'),target=574,answer=answer,classes=int(classes),nodes=int(nodes),
           input=sha256(inp.read_bytes()).hexdigest(),seconds=round(monotonic()-start,3))
    if answer=='SAT':
        rows=list(map(int,result[1].split()));H=edges(mask)
        assert len(rows)==18
        for a,b in combinations(range(18),2):
            assert rows[a]>>b&1==rows[b]>>a&1
            if rows[a]>>b&1:H.add((a,b,18))
        assert len(H)==574 and all(any(t not in H for t in combinations(q,3)) for q in combinations(range(19),4))
        r['witness']=sorted(H)
    tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(r),encoding='utf8');tmp.replace(dest)
    if answer=='SAT':raise RuntimeError('Validated complete 19-point counterexample')
    return answer


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('total',type=int);ap.add_argument('workers',type=int)
    ap.add_argument('--upto',type=int,default=1736)
    ap.add_argument('--maximal-only',action='store_true')
    ap.add_argument('--exclude-snapshot',type=Path)
    a=ap.parse_args()
    folder.mkdir(exist_ok=True)
    if a.maximal_only:
        assert a.total==484
        files=sorted(p for p in (base/'maximal484/seeds').glob('*.json') if int(p.stem.split('-')[-1])<a.upto)
    else:
        files=sorted(p for p in (base/'project17').glob(f'{a.total}-*.json') if int(p.stem.split('-')[-1])<a.upto)
    assert files
    parents=set()
    incomplete=[]
    for f in files:
        r=json.loads(f.read_text())
        if not r['complete']:incomplete.append(f.name)
        parents.update(int(s,16) for s in r['children'])
    known={int(row['canonical'],16) for row in models}
    terminals=set();coverage=[]
    for p in sorted(parents):
        if a.maximal_only:
            assert all(p>>i&1 or any(p&c==c for c in clauses) for i,clauses in enumerate(blocks))
            saturated,add=p,0
        else:saturated,add=saturate(p)
        if saturated not in known:terminals.add(saturated)
        coverage.append([format(p,'x'),format(add,'x'),format(saturated,'x')])
    tag=f'{a.total}-{len(files)}-{len(parents)}'+('-maximal' if a.maximal_only else '')
    rec=dict(sourcefiles=len(files),parents=len(parents),incomplete=incomplete,terminals=len(terminals),coverage=coverage)
    if a.exclude_snapshot:
        prior=json.loads(a.exclude_snapshot.read_text())
        elsewhere={int(row[2],16) for row in prior['coverage']}
        assert elsewhere<=terminals
        terminals-=elsewhere
        rec['handled_by_other_snapshot']=len(elsewhere)
        tag+='-remaining'
    (folder/f'coverage-{tag}.json').write_text(json.dumps(rec),encoding='utf8')
    print('sources',len(files),'parents',len(parents),'terminals to test',len(terminals),'incomplete',len(incomplete),flush=True)
    hist=Counter()
    with ProcessPoolExecutor(a.workers) as pool:
        for i,s in enumerate(pool.map(solve,sorted(terminals),chunksize=2),1):
            hist[s]+=1
            if i%250==0:print(i,len(terminals),hist,flush=True)
    rec.pop('coverage');rec['answers']=hist
    (folder/f'report-{tag}.json').write_text(json.dumps(rec),encoding='utf8')
    print(rec,flush=True)


if __name__=='__main__':main()

