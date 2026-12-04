from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse, hashlib, json, subprocess, time
HERE=Path(__file__).resolve().parent
REF=HERE.parent/'continuous-10000000000000000000000-10000000000000000000'
RS=(0,6,9,12,17,18,34,37,43,57,63,69,74,85,88,91,94,114,119,120,131,139,142,145,148,170,171,176,190,196,199,205,207,221,224,227,247,256,264,272,309)
L=10**22; H=L+10**19; B=116396280
assert len(set(RS))==41
def bounds(r):
    a=360360*r; return (L-a)//B+1,(H-a)//B

def job(spec):
    r,label,first,count=spec
    data=HERE/f'{label}-{r}.txt'; cert=HERE/f'{label}-{r}.json'
    proc=subprocess.run([str(HERE/'affine.exe'),str(r),str(first),str(count),str(data)],check=True,capture_output=True,text=True)
    fields=proc.stdout.split();assert list(map(int,fields[:3]))==[r,first,count]
    raw=list(map(int,data.read_text().split()))
    assert raw==sorted(set(raw)) and len(raw)==int(fields[4])
    if raw:assert first<=raw[0]<=raw[-1]<first+count
    ref=REF/f'rough-{143*r}.txt'
    assert ref.is_file(),ref
    other=[t for t in map(int,ref.read_text().split()) if first<=t<first+count]
    assert raw==other,(r,len(raw),len(other),sorted(set(raw)^set(other))[:8])
    fingerprint=hashlib.sha256(''.join(f'{t}\n' for t in raw).encode('ascii')).hexdigest()
    out=dict(r=r,root=143*r,first_t=first,count=count,rough=len(raw),sha256_lf=fingerprint,seconds=float(fields[5]))
    cert.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print(label,r,count,len(raw),'match',fields[5],flush=True)
    return out
if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('phase',choices=['ends','full']);arg.add_argument('--workers',type=int,default=6);o=arg.parse_args()
    jobs=[]
    for r in RS:
        first,last=bounds(r)
        if o.phase=='full': jobs.append((r,'full',first,last-first+1))
        else:
            span=300_000_000
            jobs.extend([(r,'begin',first,span),(r,'end',last-span+1,span)])
    t0=time.monotonic()
    with ThreadPoolExecutor(o.workers) as ex:rows=list(ex.map(job,jobs))
    summary=dict(phase=o.phase,rows=rows,parameter_count=sum(x['count'] for x in rows),rough=sum(x['rough'] for x in rows),seconds=time.monotonic()-t0)
    (HERE/f'{o.phase}-summary.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
    print('complete',len(rows),summary['parameter_count'],summary['rough'],summary['seconds'],flush=True)
