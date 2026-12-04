"""Compare the exact intervals in the production C++ loop with independent divisor enumeration."""
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
from random import Random
import subprocess,sys,json,hashlib
from sympy import divisors,isprime,primerange
ROOT=Path(__file__).resolve().parent
src=(ROOT/'geo-tail.cpp').read_text()
entry=src.split('int main(int argc,char**argv)')[0]
core=src.split('                W N=(W)B*M-c*d;',1)[1].split('\n            }\n        }\n    }',1)[0]
# The body, including every per-span and per-candidate computation, is shared verbatim.
control=entry+'''
int main(){
U cases;std::cin>>cases;Counts stats;
std::ostream& deferred=std::cerr;std::ostream& hits=std::cout;
std::array<bool,64> sq64{};std::array<bool,63> sq63{};
for(U j=0;j<64;++j){sq64[j*j%64]=true;sq63[j*j%63]=true;}
for(U id=0;id<cases;++id){
U p4=id,p5=0,p,B,M,d,h,count,cap=1000000000000ULL;
std::cin>>p>>B>>M>>d>>h>>count;
U c=B-M;std::vector<Span> spans(count);
for(auto &item:spans)std::cin>>item.low>>item.high;
W N=(W)B*M-c*d;'''+core+'''
}
std::cerr<<"COUNTS "<<stats.direct<<' '<<stats.trace<<' '<<stats.deferred<<' '<<stats.hits;
}
'''
(ROOT/'geo-kernel-check.cpp').write_text(control)
subprocess.run(['g++','-O3','-std=c++17','-o','geo-kernel-check.exe','geo-kernel-check.cpp'],cwd=ROOT,check=True)
rng=Random(34781);cases=[]
for q,r in combinations(primerange(19,600),2):
    d=rng.choice([1,3])
    t=q+r-1
    if gcd(q*r,t)!=1:continue
    c=(-d*pow(q*r,-1,t))%t
    if c==0:continue
    B=(c*q*r+d)//t
    if B%2 or c%2==0:c+=t;B=(c*q*r+d)//t
    M=B-c
    if B%2 or M%2!=1 or gcd(B,M)!=1:continue
    p=rng.randrange(14,q)
    h=3 if d==1 else 1
    N=B*M-c*d;x=c*q-B;end=isqrt(N-1)
    if not 1<=x<=end:continue
    pattern=len(cases)%4
    if pattern==0:span=[(1,h*end)]
    elif pattern==1:span=[(h*x,h*x)]
    elif pattern==2:span=[(h*max(1,x//2),h*min(end,3*x//2))]
    else:span=[(1,max(1,h*x-1)),(h*x+1,max(h*x+1,h*end))]
    cases.append((p,B,M,d,h,span))
    if len(cases)==1700:break
for i in range(400):
    c=rng.randrange(1,110,2)
    B=rng.randrange(32,40000,2)
    if gcd(B,c)!=1 or B<=c:continue
    d=rng.choice([1,3]);h=3 if d==1 else 1
    N=B*(B-c)-c*d
    if N<4:continue
    end=isqrt(N-1)
    l=rng.randrange(1,end+1);r=rng.randrange(l,end+1)
    cases.append((17,B,B-c,d,h,[(h*l,h*r)]))
expected=set()
for i,(p,B,M,d,h,spans) in enumerate(cases):
    c=B-M;N=B*M-c*d
    for x in divisors(N):
        if x*x>=N:break
        if (x+B)%c or (N//x+B)%c:continue
        q=(x+B)//c;r=(N//x+B)//c
        if q>p and any(lo<=h*x<=hi for lo,hi in spans) and isprime(q) and isprime(r):
            expected.add((i,int(q),int(r)))
data=str(len(cases))+'\n'+''.join(' '.join(map(str,(p,B,M,d,h,len(w),*(v for it in w for v in it))))+'\n' for p,B,M,d,h,w in cases)
proc=subprocess.run([str(ROOT/'geo-kernel-check.exe')],input=data,text=True,capture_output=True,check=True)
found=set()
for row in proc.stdout.splitlines():
    i,_,_,q,r=map(int,row.split())
    if isprime(q) and isprime(r):found.add((i,q,r))
assert found==expected,(list(expected-found)[:10],list(found-expected)[:10])
info=dict(cases=len(cases),positive_cases=len({i for i,q,r in expected}),prime_pairs=len(expected),statistics=proc.stderr,
    production_sha256=hashlib.sha256((ROOT/'geo-tail.cpp').read_bytes()).hexdigest())
print(info)
(ROOT/'geo-kernel-check.json').write_text(json.dumps(info,indent=2))
