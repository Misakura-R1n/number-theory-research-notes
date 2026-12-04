import argparse
import json
import math
from pathlib import Path
import subprocess
import sys
import time

from sympy import divisor_count,divisors
from local_profiles import find
from profile_gpu import sweep

HERE = Path(__file__).resolve().parent
ROOTS = {0,858,1287,1716,2431,2574,4862,5291,6149,8151,9009,9867,10582,
         12155,12584,13013,13442,16302,17017,17160,18733,19877,20306,20735,
         21164,24310,24453,25168,27170,28028,28457,29315,29601,31603,32032,
         32461,35321,36608,37752,38896,44187}
M = 116396280
J = (1,2,3,4,5,6,8,9,10,12,18,20,24)
BASE = 10**22


def validate_roots():
    card={int(d):int(divisor_count(d)) for d in divisors(M)}
    feasible=set()
    excluded=[]
    for i in range(M//360360):
        a=i*360360
        for j in range(1,2*card[M]+1):
            d=math.gcd(a-j,M)
            if 2*card[d]>j+2:
                assert BASE-j>d*d
                excluded.append((a,j,d))
                break
        else:
            feasible.add(a//2520)
    assert feasible==ROOTS and len(excluded)==282
    assert all(360360%j==0 and 4*int(divisor_count(j))>j+2
               and BASE-j>(65521*j)**2 for j in J)
    return excluded


def gpu_class(root,low,width,folder,check=False):
    a=2520*root
    first=(low-a)//M+1
    last=(low+width-a)//M
    count=last-first+1
    assert root in ROOTS and low>=BASE and 0<count<=2**37-32
    outfile=folder/f"rough-{root}.txt"
    start=time.monotonic()
    rough=sweep(a,M,first,count,J,outfile,20011 if check else 65521,universal=True)
    if check:
        ref=folder/f"cpu-{root}.txt"
        args=[HERE/"tuple_sieve.exe",a,M,first,count,ref,"--universal",*J]
        subprocess.run(list(map(str,args)),check=True)
        assert ref.read_bytes()==outfile.read_bytes()
    res=dict(root=root,a=a,modulus=M,first=first,last=last,
             count=count,rough=rough,seconds=round(time.monotonic()-start,2))
    (folder/f"class-{root}.json").write_text(json.dumps(res),encoding="utf8")
    print(root,count,rough,flush=True)


def campaign(low,width):
    excluded=validate_roots()
    folder=HERE/f"continuous-{low}-{width}"
    folder.mkdir(exist_ok=True)
    (folder/"root-exclusions.json").write_text(json.dumps(excluded),encoding="utf8")
    for r in sorted(ROOTS):
        subprocess.run([sys.executable,"-u",__file__,str(low),str(width),"--root",str(r)],check=True)
    all_ns=[]
    total=0
    for r in sorted(ROOTS):
        item=json.loads((folder/f"class-{r}.json").read_text())
        ts=list(map(int,(folder/f"rough-{r}.txt").read_text().split()))
        assert len(ts)==item["rough"] and len(ts)==len(set(ts))
        ns=[M*t+2520*r for t in ts]
        assert all(low<n<=low+width for n in ns)
        all_ns.extend(ns)
        total+=item["count"]
    assert len(all_ns)==len(set(all_ns))
    (folder/"candidates.txt").write_text("".join(f"{n}\n" for n in sorted(all_ns)),encoding="utf8")
    print("interval",low,low+width,"parameters",total,"remaining",len(all_ns),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("low",type=int)
    parser.add_argument("width",type=int)
    parser.add_argument("--root",type=int)
    parser.add_argument("--check",action="store_true")
    opts=parser.parse_args()
    if opts.root is not None:
        folder=HERE/f"continuous-{opts.low}-{opts.width}"
        folder.mkdir(exist_ok=True)
        gpu_class(opts.root,opts.low,opts.width,folder,opts.check)
    else:
        campaign(opts.low,opts.width)
