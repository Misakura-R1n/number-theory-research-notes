import ctypes as C
import gc
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import math
import subprocess
import sys
import time

import numpy as np
from sympy import factorint, isprime, primerange
from sympy.ntheory.modular import crt
from affine import assess, profiles
from local_profiles import find
from tuple_study import run_sieve

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("opencl_support", HERE/"zero-family"/"zero-gpu.py")
cl = module_from_spec(spec)
spec.loader.exec_module(cl)


def sweep(a,b,first,count,shifts,out,pmax,universal=False):
    batch=2**28
    cap=batch//8
    if not (0<count<=2**37-32 and max(shifts)<=24 and max(factorint(b))<=541):
        raise ValueError("outside kernel's supported ranges")
    device,ctx,queue,coarse,fine=cl.init()
    gs={j:math.gcd(a-j,b) for j in shifts}
    assert all((a+b*first-j)//g>pmax for j,g in gs.items())
    dense,tail,base,masks=[],[],[],[]
    for p in primerange(2,pmax+1):
        if universal and p <= 19:
            continue
        recip=2**32//p
        if p<=541:
            banned=set()
            for j,g in gs.items():
                u=(a-j)//g
                v=b//g
                if v%p:
                    banned.add((-u*pow(v,-1,p)-first)%p)
                elif u%p==0:
                    raise ArithmeticError("affine form has fixed divisor")
            if not banned:
                continue
            dense.append((p,recip,len(masks),0))
            for w in range(p):
                masks.append(sum(1<<bit for bit in range(32) if (32*w+bit)%p not in banned))
        else:
            c=b%p
            tail.append((p,recip,c,(c*batch)%p))
            base.append((a+c*(first%p))%p)
    def bind_array(xs):
        buf=np.ascontiguousarray(xs,dtype=np.uint32)
        return cl.alloc(ctx,buf.nbytes,buf)
    dense_buf,mask_buf,tail_buf,base_buf=map(bind_array,(dense,masks,tail,base))
    ids=cl.alloc(ctx,4*cap)
    hits=cl.alloc(ctx,4*cap)
    n1,n2=cl.alloc(ctx,4),cl.alloc(ctx,4)
    zero=cl.U(0)
    wanted=cl.U(sum(1<<j for j in shifts))
    def launch(kernel,items):
        global_size=cl.Z((items+63)//64*64)
        local_size=cl.Z(64)
        cl.safe(cl.run(queue,kernel,1,None,C.byref(global_size),C.byref(local_size),0,None,None))
    def read_count(buf):
        result=cl.U()
        cl.safe(cl.read(queue,buf,1,0,4,C.byref(result),0,None,None))
        if result.value>cap:raise RuntimeError("device buffer capacity exceeded")
        return result.value
    num=0
    with out.open("w") as fp:
        for bno,start in enumerate(range(0,count,batch)):
            size=min(batch,count-start)
            words=(size+31)//32
            last=(1<<(size%32))-1 if size%32 else 2**32-1
            for buf in (n1,n2):
                cl.safe(cl.write(queue,buf,1,0,4,C.byref(zero),0,None,None))
            cl.bind(coarse,dense_buf,mask_buf,cl.U(len(dense)),cl.U(last),
                    cl.U(start//32),cl.U(words),cl.U(cap),n1,ids)
            launch(coarse,words)
            k=read_count(n1)
            if not k:continue
            cl.bind(fine,tail_buf,base_buf,cl.U(len(tail)),wanted,cl.U(bno),ids,cl.U(k),n2,hits)
            launch(fine,k)
            m=read_count(n2)
            if m:
                values=np.empty(m,np.uint32)
                cl.safe(cl.read(queue,hits,1,0,values.nbytes,values.ctypes.data,0,None,None))
                for v in np.sort(values):
                    fp.write(str(first+start+int(v))+"\n")
                num+=m
    return num


def family(coords,top):
    h=dict(coords)
    moduli=[64,27,25,7]+list(primerange(11,top+1))
    bases=[2,3,5,7]+list(primerange(11,top+1))
    residues=[-h.get(p,0) for p in bases]
    a,b=crt(moduli,residues)
    return int(a),int(b)


def campaign(root,top,span,run,depth,check=False):
    coords=find()[root]
    a,b=family(coords,top)
    first=(10**22-a)//b+1+run*span
    forms={j:g for j,g,cap in profiles(a,b,depth) if cap<=3}
    assert all(cap>=2 for j,g,cap in profiles(a,b,depth))
    outdir=HERE/"nonzero_gpu"
    outdir.mkdir(exist_ok=True)
    stem=f"r{root}-p{top}-k{depth}-s{span}-i{run}"
    raw=outdir/(stem+".txt")
    started=time.monotonic()
    num=sweep(a,b,first,span,forms,raw,20011 if check else 65521)
    if check:
        ref=outdir/(stem+"-cpu.txt")
        run_sieve(a,b,first,span,ref,forms.items())
        assert raw.read_bytes()==ref.read_bytes()
        print("matched",num,flush=True)
        return
    hist={}
    best=[]
    with raw.open() as f:
        for line in f:
            t=int(line)
            n=a+b*t
            if not all(isprime((n-j)//g) for j,g in forms.items()):continue
            tr=assess(n,200)
            prefix=len(tr)-int(tr[-1][1]>tr[-1][0]+2)
            hist[prefix]=hist.get(prefix,0)+1
            if not best or prefix>=max(x["prefix"] for x in best):
                best.append(dict(n=n,prefix=prefix,trace=tr))
    result=dict(a=a,b=b,first=first,span=span,root=root,coordinates=coords,
                hard=forms,rough=num,prefixes=hist,records=best,seconds=round(time.monotonic()-started,2))
    (outdir/(stem+".json")).write_text(json.dumps(result),encoding="utf8")
    print(stem,num,hist,flush=True)


if __name__=="__main__":
    root,top,span,run,depth=map(int,sys.argv[1:6])
    campaign(root,top,span,run,depth,check="--check" in sys.argv[6:])
