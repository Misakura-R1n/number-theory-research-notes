from pathlib import Path
import json
import math
import subprocess
import sys
import time
from sympy import isprime
from affine import assess
from continuous import J
from profile_gpu import sweep

P=Path(__file__).resolve().parent


def scan(index,period):
    all_targets=json.loads((P/"hybrid-targets.json").read_text())
    target=all_targets[index]
    a,b=target["a"],target["b"]
    span=100_000_000_000
    first=(10**22+10**20-a)//b+1+period*span
    directory=P/"hybrid-search"
    directory.mkdir(exist_ok=True)
    stem=f"class{index}-part{period}"
    raw=directory/(stem+".txt")
    start=time.monotonic()
    count=sweep(a,b,first,span,J,raw,65521)
    gs={j:math.gcd(a-j,b) for j in J}
    tuples=[]
    for line in raw.read_text().split():
        t=int(line)
        n=a+b*t
        if all(isprime((n-j)//g) for j,g in gs.items()):
            tr=assess(n,260)
            pref=len(tr)-int(tr[-1][1]>tr[-1][0]+2)
            tuples.append(dict(n=n,prefix=pref,trace=tr))
    result=dict(index=index,part=period,a=a,b=b,first=first,span=span,rough=count,
                tuples=tuples,seconds=round(time.monotonic()-start,2))
    (directory/(stem+".json")).write_text(json.dumps(result),encoding="utf8")
    print(stem,count,[(x["n"],x["prefix"]) for x in tuples],flush=True)


if __name__=="__main__":
    if len(sys.argv)>1:
        scan(int(sys.argv[1]),int(sys.argv[2]))
    else:
        for part in range(4):
            for i in range(4):
                subprocess.run([sys.executable,"-u",__file__,str(i),str(part)],check=True)
