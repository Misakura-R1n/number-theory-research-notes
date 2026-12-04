import argparse,json
from pathlib import Path
from math import prod
from collections import Counter

def up(a,b):return -(-a//b)
def plan(f,cap):
    data=json.loads(f.read_text())
    fourth=data.get('fourth',257);fifth=data['q5']
    R=255*fourth*fifth;F=256*(fourth-1)*(fifth-1);g=F-R
    counts=Counter();cheap=[];hard=[]
    for a,b,spans in data['sections']:
        lo=max(fifth+1,up(F+a,g));hi=(F+b)//g
        if hi<lo:continue
        u=g*lo-F;B=F*(hi-1)
        NN=B*R*hi
        easy=[];remain=[]
        for c,d in spans:
            nd=1+(d-c)//(2*u)
            nt=2+up(3*NN*(d-c),4*u*u*c*d)
            if (2*B+d+NN//c)//u>=2**60:nt=nd
            estimate=min(nd,nt)
            if estimate<=cap:
                easy.append([c,d]);counts['budget_before_prime_sieve']+=estimate*(hi-lo+1)
            else:remain.append([c,d])
        if easy:cheap.append([a,b,easy])
        if remain:
            hard.append([a,b,remain]);counts['p_projection']+=hi-lo+1
    for name,sections in [('easy',cheap),('hard',hard)]:
        path=f.with_name(f.stem+f'-{name}{cap}.txt')
        with path.open('w') as out:
            print(fourth,fifth,len(sections),file=out)
            for a,b,v in sections:print(a,b,len(v),*(x for z in v for x in z),file=out)
    print(fifth,cap,dict(counts),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('files',nargs='+',type=Path);ap.add_argument('--cap',type=int,default=1000);v=ap.parse_args()
    for f in v.files:plan(f,v.cap)
