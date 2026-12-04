"""Audit orbit coverage, retries, and solver receipts for the fixed 1,909 cores."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import json

def audit(root):
    manifest=json.loads((root/'complete.json').read_bytes())
    hashes=json.loads((root/'inputs.json').read_bytes())['hashes']
    for filename,want in hashes.items():
        assert sha256((root.parent/filename).read_bytes()).hexdigest()==want
    totals=Counter()
    counts=[]
    for index in range(1909):
        label=f'{index:04d}'
        rows=[tuple(map(int,line.split())) for line in (root/'inputs'/f'{label}.txt').read_bytes().splitlines()]
        assert all(seed==index and mask.bit_count()==4 and mult>0 for seed,mask,mult in rows)
        assert len({mask for _,mask,_ in rows})==len(rows)
        assert sum(mult for _,_,mult in rows)==2380
        totals['orbits']+=len(rows)
        for i,stage in enumerate(manifest['stages']):
            if not rows:break
            folder=root/stage['stage'];data=(folder/f'{label}.tsv').read_bytes()
            receipt=json.loads((folder/f'{label}.json').read_bytes())
            assert sha256(data).hexdigest()==receipt['sha256']
            verdict_rows=[tuple(map(int,l.split())) for l in data.splitlines()]
            assert len(verdict_rows)==len(rows)==receipt['rows']
            retry=[]
            for r,h in zip(verdict_rows,rows):
                assert r[:3]==h and r[3] in (0,2)
                if r[3]==2:retry.append(h)
                else:
                    totals['resolved']+=1;totals['expanded']+=h[2]
                totals[stage['stage']]+=1
            rows=retry
        assert not rows
    assert totals['orbits']==totals['resolved']==1475131 and totals['expanded']==4543420
    assert all(totals[s['stage']]==s['rows'] for s in manifest['stages'])
    return dict(totals)
if __name__=='__main__':
    folder=Path(__file__).resolve().parent/'full-c13'
    record=audit(folder);print(record)
    (folder/'receipt-audit.json').write_text(json.dumps(record))

