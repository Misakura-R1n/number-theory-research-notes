from pathlib import Path
from math import gcd
import argparse,json
from sympy import primerange
from collections import Counter

def merge(rows):
    out=[]
    for a,b in sorted(rows):
        if a>b:continue
        if out and a<=out[-1][1]+1:out[-1][1]=max(b,out[-1][1])
        else:out.append([a,b])
    return out

def make(f,output):
    rec=f.read_text().splitlines()
    fourth,fifth,n=map(int,rec[0].split())
    assert n==len(rec)-1
    R=255*fourth*fifth
    F=256*(fourth-1)*(fifth-1);g=F-R
    rows=[]
    for row in rec[1:]:
        a,b,k,*v=map(int,row.split());assert k>0 and len(v)==2*k
        rows.append((max(fifth+1,-(-(F+a)//g)),(F+b)//g))
    spans=merge(rows)
    count=0
    for lo,hi in spans:
        for p in primerange(lo,hi+1):
            B,M=F*(p-1),R*p;h=gcd(B,M)
            if 3%h==0:
                print(fourth,fifth,p,B//h,M//h,1,file=output);count+=1
    print(fifth, sum(b-a+1 for a,b in spans),len(spans),count,flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('out',type=Path);ap.add_argument('files',type=Path,nargs='+');args=ap.parse_args()
    with args.out.open('w') as f:
        for path in args.files:make(path,f)
