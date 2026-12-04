import gzip,hashlib,json,sys
from pathlib import Path
from replay import B,BASE,END,HERE,RS,WIDTH,SHIFT,CHECK_DIR
POINTS=HERE.parent.parent/'continuous-audit'/'windows'
def run(i):
    low=END+i*WIDTH;high=low+WIDTH;name=f'{low}-{high}'
    folder=CHECK_DIR/name
    if not (folder/'verified.json').is_file() or not (POINTS/name/'audit.json').is_file():return None
    refs=POINTS/name/'certificates.jsonl'
    nums={BASE*r+B*int(t) for r in RS for t in (folder/f'r-{r}.txt').read_text().split()}
    expected=set(nums); seen=0
    with gzip.open(folder/'point-witnesses.tsv.gz','wt',encoding='ascii',newline='\n') as keep, refs.open(encoding='utf8') as src:
        for line in src:
            row=json.loads(line);n=row['n']
            if n not in expected:continue
            j=row['j'];m=n-j
            assert low<n<=high and 0<j<n
            ds=set()
            for d in row['divisors']:
                assert d>0 and m%d==0
                ds.update((d,m//d))
            assert len(ds)>=j+3 and all(d>0 and m%d==0 for d in ds)
            divs=sorted(ds)[:j+3]
            keep.write('\t'.join(map(str,[n,j,*divs]))+'\n')
            expected.remove(n);seen+=1
    assert not expected
    basic=json.loads((folder/'verified.json').read_text())
    assert seen==basic['independent_cpu_extended']
    res=dict(lo=low,hi=high,source_witness_sha256=hashlib.sha256(refs.read_bytes()).hexdigest(),independently_rechecked_survivors=seen,total_parameters=basic['parameter_count'])
    (folder/'points-replayed.json').write_text(json.dumps(res,indent=2)+'\n',encoding='utf-8')
    return res
if __name__=='__main__':
    out=[]
    for i in range(9):
        lo=END+WIDTH*i; path=CHECK_DIR/f'{lo}-{lo+WIDTH}'/'points-replayed.json'
        if path.exists() and '--fresh' not in sys.argv:r=json.loads(path.read_text())
        else:r=run(i)
        if r:out.append(r)
    print('windows',len(out),'points',sum(r['independently_rechecked_survivors'] for r in out))
    if len(out)==9:
        summary=dict(windows=out,lower_exclusive=END,upper_inclusive=END+9*WIDTH,parameter_count=sum(r['total_parameters'] for r in out),independent_survivors=sum(r['independently_rechecked_survivors'] for r in out))
        (HERE/'independent-9e19.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
