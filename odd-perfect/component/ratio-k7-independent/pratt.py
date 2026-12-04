from pathlib import Path
from math import gcd,prod,isqrt
import gzip,hashlib,json,subprocess,sys,time
gp='gp'
limit=100000
def make(ps):
    code=r"""
seen=Map();
cert(p)={if(p<=100000 || mapisdefined(seen,p),return());my(f=factor(p-1));for(i=1,matsize(f)[1],cert(f[i,1]));my(a=1);while(a++; !prod(i=1,matsize(f)[1],gcd(lift(Mod(a,p)^((p-1)/f[i,1]))-1,p)==1),);if(lift(Mod(a,p)^(p-1))!=1,error("not-prime"));print([p,a,vector(matsize(f)[1],j,[f[j,1],f[j,2]])]);mapput(seen,p,1);};
"""
    code+=''.join('cert(%d);\n'%p for p in ps if p>limit)+'print("DONE ",#seen);\nquit()\n'
    t=time.monotonic()
    pr=subprocess.run([gp,'-fq'],input=code.encode(),capture_output=True)
    if pr.returncode or b'***' in pr.stderr:raise RuntimeError(pr.stderr[-1000:])
    lines=pr.stdout.splitlines()
    assert lines.pop()==b'DONE '+str(len(lines)-0).encode()
    raw=b'\n'.join(lines)+b'\n'
    Path('pratt.jsonl.gz').write_bytes(gzip.compress(raw,mtime=0))
    print('pratt creation',len(lines),round(time.monotonic()-t,2))
def verify(ps):
    sieve=bytearray([1])*(limit+1);sieve[0:2]=b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:sieve[p*p::p]=bytes(len(sieve[p*p::p]))
    known={p for p in range(limit+1) if sieve[p]};rows=0
    for line in gzip.decompress(Path('pratt.jsonl.gz').read_bytes()).splitlines():
        p,a,fac=json.loads(line)
        assert p>limit and p not in known and fac and all(q in known and e>=1 for q,e in fac)
        assert prod(q**e for q,e in fac)==p-1 and pow(a,p-1,p)==1
        assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in fac)
        known.add(p);rows+=1
    assert ps<=known
    return rows
if __name__=='__main__':
    ps=set(map(int,Path('factor-primes.txt').read_text().split()))
    if '--make' in sys.argv:make(sorted(ps))
    print('verified',verify(ps),'covering',len(ps),'factor primes')
