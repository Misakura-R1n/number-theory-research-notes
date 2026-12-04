import gzip,hashlib,json,sys
from pathlib import Path
from replay import HERE,BASE,B,END,WIDTH,RS,SHIFT,J13,PRIMES,roots_in,tau,GOLD,CHECK_DIR
from math import gcd
PRIME_SET=set(PRIMES)
def digest(blob):return hashlib.sha256(blob).hexdigest()
def audit(i):
    lo=END+i*WIDTH;hi=lo+WIDTH;folder=CHECK_DIR/f'{lo}-{hi}'
    if not (folder/'points-replayed.json').exists():return None
    cpu=set();man=[]
    for r in RS:
        first,last=roots_in(r,lo,hi);raw=(folder/f'r-{r}.txt').read_bytes()
        ts=list(map(int,raw.split()));assert ts==sorted(set(ts)) and all(first<=t<=last for t in ts)
        cpu.update(BASE*r+B*t for t in ts)
        man.append(dict(r=r,first=first,parameter_count=last-first+1,cpu_survivors=len(ts),sha256=digest(raw)))
    gpu_path=GOLD/f'{lo}-{hi}'/'candidates.txt';raw=gpu_path.read_bytes(); sequence=list(map(int,raw.split()));gpu=set(sequence)
    assert sequence==sorted(gpu) and all(lo<n<=hi for n in gpu) and cpu<=gpu
    residual=set(gpu)-cpu
    nk=len(residual)
    extras=folder/'extra-witnesses.tsv.gz'
    with gzip.open(extras,'rt',encoding='ascii') as src:
        for row in src:
            n,j,p,d=map(int,row.split());assert n in residual and lo<n<=hi
            r=(n%B)//BASE
            assert j not in J13 and SHIFT[r][j]==d and p in PRIME_SET and gcd(p,d)==1
            assert (n-j)%(p*d)==0 and (p*d)**2 < n-j and 4*tau(d)>j+2
            residual.remove(n)
    assert not residual
    points=folder/'point-witnesses.tsv.gz'
    remaining=set(cpu)
    maxj=0
    with gzip.open(points,'rt',encoding='ascii') as src:
        for row in src:
            n,j,*divs=map(int,row.split());assert n in remaining and 0<j<n
            assert len(set(divs))>=j+3 and all(d>0 and (n-j)%d==0 for d in divs)
            remaining.remove(n);maxj=max(maxj,j)
    assert not remaining
    result=dict(lower_exclusive=lo,upper_inclusive=hi,parameter_count=sum(a['parameter_count'] for a in man),j13=len(gpu),independent_cpu=len(cpu),explicit_extra_exclusions=nk,max_point_shift=maxj,class_files=man,gpu_sha256=digest(raw),extra_archive_sha256=digest(extras.read_bytes()),point_archive_sha256=digest(points.read_bytes()))
    return result
if __name__=='__main__':
    results=[]
    for i in range(9):
        lo=END+i*WIDTH;name=f'{lo}-{lo+WIDTH}'
        f=CHECK_DIR/name/'standalone-verified.json'
        if f.is_file() and '--fresh' not in sys.argv:res=json.loads(f.read_text())
        else:
            res=audit(i)
            if res:f.write_text(json.dumps(res,indent=2)+'\n',encoding='utf8')
        if res:results.append(res)
    keys=('parameter_count','j13','independent_cpu','explicit_extra_exclusions')
    aggregate=dict(windows=len(results),lower_exclusive=END,upper_inclusive=END+len(results)*WIDTH,**{k:sum(r[k] for r in results) for k in keys})
    print(aggregate)
    if len(results)==9:(HERE/'standalone-verified.json').write_text(json.dumps(aggregate,indent=2)+'\n',encoding='utf8')
