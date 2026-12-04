from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256
from math import gcd,isqrt,prod
from functools import cache
from collections import Counter
import argparse,gzip,json,os,subprocess,time

HERE=Path(__file__).resolve().parent; ORIGINAL=HERE.parent
END=10**22+10**19; WIDTH=10**19; B=116396280; BASE=360360
J13={1,2,3,4,5,6,8,9,10,12,18,20,24}
PROFILE=json.loads((ORIGINAL/'extended-profiles.json').read_text())
SHIFT={x['r']:{j:d for j,d in x['shifts']} for x in PROFILE['rows']}
RS=sorted(SHIFT);assert len(RS)==41
GOLD=ORIGINAL.parent/'continuous-fast'/'windows'
CHECK_DIR=HERE/'windows';CHECK_DIR.mkdir(exist_ok=True)
PRIMES=[p for p in range(23,65522) if all(p%k for k in range(2,isqrt(p)+1))]
STAGES=[[(p,p) for p in PRIMES if lo<=p<=hi] for lo,hi in [(23,541),(542,8191),(8192,65521)]]
def tree(ps):
    if len(ps)==1:return ps[0][0]
    m=len(ps)//2;left=tree(ps[:m]);right=tree(ps[m:])
    return (val(left)*val(right),left,right)
def val(t):return t if isinstance(t,int) else t[0]
TREES=[tree(p) for p in STAGES]
def first_divisor(g,t):
    while not isinstance(t,int):
        if gcd(g,val(t[1]))>1:t=t[1]
        else:t=t[2]
    assert g%t==0
    return t
@cache
def tau(d):return sum(1+(v*v<d) for v in range(1,isqrt(d)+1) if d%v==0)
for r,table in SHIFT.items():
    assert J13<=table.keys()
    for j,d in table.items():
        assert B%d==0 and (BASE*r-j)%d==0 and 4*tau(d)>j+2 and (65521*d)**2<END-j
EXTRA={r:[(j,d) for j,d in table.items() if j not in J13] for r,table in SHIFT.items()}

def rejection(n,r):
    for stage in TREES:
        m=val(stage)
        for j,d in EXTRA[r]:
            g=gcd(n-j,m)
            if g>1:
                p=first_divisor(g,stage)
                s=d*p
                assert gcd(d,p)==1 and (n-j)%s==0 and s*s<n-j and 4*tau(d)>j+2
                return j,p,d
    return None
def run_kernel(r,start,count,path,mode):
    exe=HERE/'affine-fast.exe' if mode=='ext' else ORIGINAL/'affine.exe'
    args=[str(exe),str(r),str(start),str(count),str(path)]
    if mode=='ext':args.extend(str(i) for i in SHIFT[r])
    result=subprocess.run(args,check=True,capture_output=True,text=True).stdout
    fields=result.split(); assert list(map(int,fields[:3]))==[r,start,count]
    vals=list(map(int,path.read_text().split()));assert int(fields[4])==len(vals) and vals==sorted(set(vals))
    assert not vals or start<=vals[0]<=vals[-1]<start+count
    return vals
def roots_in(r,lo,hi):
    a=BASE*r;return (lo-a)//B+1,(hi-a)//B
def crossing(r):
    first,last=roots_in(r,END-20_000_000_000_000_000,END+20_000_000_000_000_000)
    base=HERE/f'boundary-base-{r}.txt'; ext=HERE/f'boundary-ext-{r}.txt'
    src=run_kernel(r,first,last-first+1,base,'base');actual=run_kernel(r,first,last-first+1,ext,'ext')
    expected=[];bad=[]
    for t in src:
        n=BASE*r+B*t;w=rejection(n,r)
        if w is None:expected.append(t)
        else:bad.append([t,*w])
    assert actual==expected
    return dict(r=r,first_t=first,count=last-first+1,j13=len(src),extended=len(actual),extra_eliminated=bad)
def complete_one(args):
    folder,r,lo,hi=args;first,last=roots_in(r,lo,hi);path=folder/f'r-{r}.txt'
    return run_kernel(r,first,last-first+1,path,'ext')
def confirm(folder,lo,hi,results):
    expected_path=GOLD/f'{lo}-{hi}'/'candidates.txt';done=expected_path.parent/'done.json'
    if not done.is_file():return None
    gpu=expected_path.read_bytes()
    full={BASE*r+B*t for r,vals in zip(RS,results) for t in vals}
    eligible=set(); seen=set();count=0; excluded=Counter()
    with gzip.open(folder/'extra-witnesses.tsv.gz','wt',encoding='ascii',newline='\n') as f:
        prev=lo
        for line in gpu.splitlines():
            n=int(line);assert prev<n<=hi;prev=n; count+=1
            q,rem=divmod(n%B,BASE);assert rem==0 and q in SHIFT
            w=rejection(n,q)
            if w is None:eligible.add(n)
            else:
                j,p,d=w;excluded[j]+=1
                f.write(f'{n}\t{j}\t{p}\t{d}\n')
        assert eligible==full,(len(eligible),len(full),list(eligible^full)[:8])
    res=dict(lo=lo,hi=hi,class_count=len(RS),parameter_count=sum(roots_in(r,lo,hi)[1]-roots_in(r,lo,hi)[0]+1 for r in RS),gpu_j13=count,independent_cpu_extended=len(full),extra_witnesses=sum(excluded.values()),gpu_file_sha256=sha256(gpu).hexdigest(),by_shift=dict(sorted(excluded.items())))
    assert count==res['independent_cpu_extended']+res['extra_witnesses']
    (folder/'verified.json').write_text(json.dumps(res,indent=2)+'\n',encoding='utf8')
    return res
if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('phase',choices=['boundary','full']);arg.add_argument('--workers',type=int,default=6);arg.add_argument('--first',type=int,default=0);arg.add_argument('--last',type=int,default=9);o=arg.parse_args()
    with ThreadPoolExecutor(o.workers) as ex:
        if o.phase=='boundary':
            out=list(ex.map(crossing,RS))
            summary=dict(rows=out,rough=sum(x['j13'] for x in out),strong=sum(x['extended'] for x in out),count=sum(x['count'] for x in out))
            (HERE/'boundary.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8')
            print('boundary',summary['count'],summary['rough'],summary['strong'],flush=True)
        else:
            assert (HERE/'boundary.json').exists()
            for i in range(o.first,o.last):
                lo=END+i*WIDTH;hi=lo+WIDTH;folder=CHECK_DIR/f'{lo}-{hi}';folder.mkdir(exist_ok=True)
                if (folder/'verified.json').is_file():continue
                t=time.monotonic()
                results=list(ex.map(complete_one,[(folder,r,lo,hi) for r in RS]))
                print('replayed',i,sum(map(len,results)),round(time.monotonic()-t,3),flush=True)
                res=confirm(folder,lo,hi,results)
                if res:print('matched',i,res['gpu_j13'],res['independent_cpu_extended'],res['extra_witnesses'],round(time.monotonic()-t,3),flush=True)
