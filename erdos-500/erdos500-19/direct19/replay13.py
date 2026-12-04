"""Check every orbit identity and retry transition; optionally recompute search certificates."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess
from run13 import HERE,ROOT,SEEDS,STAGES,name,read_prefix,digest

def audit(complete):
    baseline=json.loads((ROOT/'inputs.json').read_text())
    for fn,checksum in baseline['hashes'].items():assert digest(HERE/fn)==checksum
    target=Counter();done=Counter();unresolved=Counter();nodes=Counter();layers=Counter();patterns=Counter();leaves=Counter()
    accepted_keys=set();previous=None
    src=ROOT/'inputs'
    for stage,budget in STAGES:
        folder=ROOT/stage
        if not folder.exists():break
        remaining=set()
        for inp in sorted(src.glob('*.txt')):
            seed=int(inp.stem)
            records=[list(map(int,line.split())) for line in inp.read_text().splitlines()]
            if previous is not None:
                for _,T,_ in records:assert (seed,T) in previous
            rec=folder/(name(seed)+'.tsv');receipt=folder/(name(seed)+'.json')
            if not receipt.is_file():
                if complete:raise AssertionError((stage,seed,'missing receipt'))
                continue
            m=json.loads(receipt.read_text());assert m['sha256']==digest(rec)
            rows=read_prefix(rec,records,budget);assert len(rows)==len(records)==m['rows']
            for _,T,mult,verdict,limit,vis,tt,ls,token in rows:
                key=(seed,T);assert key not in accepted_keys and T.bit_count()==4 and 0<=token<2**64
                if stage==STAGES[0][0]:target['orbits']+=1;target['expanded']+=mult
                assert verdict in (0,2);layers[stage]+=1;nodes[stage]+=vis;patterns[stage]+=tt;leaves[stage]+=ls
                if verdict==2:remaining.add(key);unresolved[stage]+=1
                else:accepted_keys.add(key);done['orbits']+=1;done['expanded']+=mult
        if previous is not None and complete:
            expected={(int(p.stem),int(x.split()[1])) for p in src.glob('*.txt') for x in p.read_text().splitlines()}
            assert expected==previous
        previous=remaining;src=folder/'pending'
        if not remaining:break
    if complete:
        assert (ROOT/'complete.json').is_file() and previous==set()
        assert target==done=={'orbits':1475131,'expanded':4543420}
    return dict(target=dict(target),unsat=dict(done),per_stage=dict(layers),unresolved=dict(unresolved),
                nodes=dict(nodes),patterns=dict(patterns),color_leaves=dict(leaves),complete=complete)

def replay(seed,T,all_stages=False):
    with TemporaryDirectory() as tmp:
        work=Path(tmp);found=False
        for stage,budget in STAGES:
            rec=ROOT/stage/(name(seed)+'.tsv')
            if not rec.is_file():continue
            for line in rec.read_text().splitlines():
                row=list(map(int,line.split()))
                if row[1]!=T:continue
                found=True
                inp=work/'input.txt';out=work/(stage+'.tsv')
                inp.write_text(' '.join(map(str,row[:3]))+'\n',encoding='ascii')
                test=subprocess.run([HERE/'enumerate13.exe',SEEDS[seed],inp,'0',str(budget),out,work/'candidate'],cwd=HERE,check=False)
                assert test.returncode==0
                replayed=list(map(int,out.read_text().split()))
                assert replayed==row,(row,replayed)
                print(stage,'exact record reproduced',row)
                if row[3]==0:return
        if not found:raise ValueError('orbit is not recorded')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seed',type=int);p.add_argument('--mask',type=lambda x:int(x,0));p.add_argument('--partial',action='store_true')
    a=p.parse_args()
    if a.seed is not None:
        assert a.mask is not None;replay(a.seed,a.mask)
    else:print(json.dumps(audit(not a.partial),indent=2))
