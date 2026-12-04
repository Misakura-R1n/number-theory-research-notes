import ctypes as C
import json, math, sys, time
from pathlib import Path
import numpy as np
from sympy import primerange
ROOT=Path(__file__).resolve().parent
P=C.c_void_p; U=C.c_uint; Q=C.c_ulonglong; Z=C.c_size_t; I=C.c_int
lib=C.WinDLL('OpenCL.dll')
def proto(name,result,*args):
    f=getattr(lib,name);f.argtypes=list(args);f.restype=result;return f
def safe(code):
    if code:raise RuntimeError('OpenCL error '+str(code))
err=I()
getPlatforms=proto('clGetPlatformIDs',I,U,C.POINTER(P),C.POINTER(U))
getDevices=proto('clGetDeviceIDs',I,P,Q,U,C.POINTER(P),C.POINTER(U))
getInfo=proto('clGetDeviceInfo',I,P,U,Z,P,C.POINTER(Z))
mkCtx=proto('clCreateContext',P,P,U,C.POINTER(P),P,P,C.POINTER(I))
mkQueue=proto('clCreateCommandQueue',P,P,P,Q,C.POINTER(I))
mkPrg=proto('clCreateProgramWithSource',P,P,U,C.POINTER(C.c_char_p),C.POINTER(Z),C.POINTER(I))
build=proto('clBuildProgram',I,P,U,C.POINTER(P),C.c_char_p,P,P)
getLog=proto('clGetProgramBuildInfo',I,P,P,U,Z,P,C.POINTER(Z))
mkK=proto('clCreateKernel',P,P,C.c_char_p,C.POINTER(I))
mkBuf=proto('clCreateBuffer',P,P,Q,Z,P,C.POINTER(I))
setArg=proto('clSetKernelArg',I,P,U,Z,P)
run=proto('clEnqueueNDRangeKernel',I,P,P,U,P,C.POINTER(Z),C.POINTER(Z),U,P,P)
read=proto('clEnqueueReadBuffer',I,P,P,U,Z,Z,P,U,P,P)
write=proto('clEnqueueWriteBuffer',I,P,P,U,Z,Z,P,U,P,P)
def bind(f,*args):
    for k,a in enumerate(args):safe(setArg(f,k,C.sizeof(a),C.byref(a)))
def alloc(ctx,n,inp=None):
    flags=1 if inp is None else 4|32
    obj=mkBuf(ctx,flags,n,None if inp is None else inp.ctypes.data,C.byref(err));safe(err.value);return P(obj)
def init():
    plat=P();safe(getPlatforms(1,C.byref(plat),None))
    dev=P();safe(getDevices(plat,4,1,C.byref(dev),None))
    name=C.create_string_buffer(256);safe(getInfo(dev,0x102b,256,name,None))
    ctx=mkCtx(None,1,C.byref(dev),None,None,C.byref(err));safe(err.value)
    queue=mkQueue(ctx,dev,0,C.byref(err));safe(err.value)
    src=C.c_char_p((ROOT/'zero-gpu.cl').read_bytes())
    prg=mkPrg(ctx,1,C.byref(src),None,C.byref(err));safe(err.value)
    res=build(prg,1,C.byref(dev),b'-cl-std=CL1.2',None,None)
    if res:
        log=C.create_string_buffer(8192);getLog(prg,dev,0x1183,len(log),log,None);raise ValueError(log.value)
    def kernel(n):
        f=mkK(prg,n.encode(),C.byref(err));safe(err.value);return f
    return name.value.decode(),ctx,queue,kernel('coarse'),kernel('fine')
def sweep(B,first,count,last,maxp,out):
    device,ctx,queue,coarse,fine=init();print('GPU',device,flush=True)
    batch=2**28;cap=batch//8
    assert 0<count<=2**37-32 and 600<maxp<=65521 and count//batch<65535
    J=[j for j in (1,2,3,4,5,6,8,9,10,12,16,18,20,24) if j<=last]
    for j in J:
        assert B%j==0 and B*first//j-1>maxp
        assert all((B//j)%p==0 for p in __import__('sympy').factorint(j))
        assert any((B//j)%t==0 for t in (3,4,7))
    dense=[]; tail=[]; plus=[]; masks=[]
    for p in primerange(2,maxp+1):
        if B%p==0:
            assert all((B//j)%p==0 for j in J)
            continue
        inv=2**32//p;c=B%p
        if p<=541:
            banned={(j*pow(c,-1,p)-first)%p for j in J}
            dense.append([p,inv,len(masks),0])
            for w in range(p):
                masks.append(sum(1<<b for b in range(32) if (32*w+b)%p not in banned))
        else:
            tail.append([p,inv,c,(c*batch)%p]);plus.append(c*(first%p)%p)
    def bufarr(a):
        n=np.ascontiguousarray(a,dtype=np.uint32);return alloc(ctx,n.nbytes,n)
    d=bufarr(dense);m=bufarr(masks);p=bufarr(tail);pb=bufarr(plus);ids=alloc(ctx,4*cap);output=alloc(ctx,4*cap)
    n1=alloc(ctx,4);n2=alloc(ctx,4);zero=U(0);s1=s2=0
    started=time.monotonic()
    with open(out,'w') as f:
        for bno,start in enumerate(range(0,count,batch)):
            size=min(count-start,batch);words=(size+31)//32
            safe(write(queue,n1,1,0,4,C.byref(zero),0,None,None))
            safe(write(queue,n2,1,0,4,C.byref(zero),0,None,None))
            endmask=(1<<(size%32))-1 if size%32 else 2**32-1
            bind(coarse,d,m,U(len(dense)),U(endmask),U(start//32),U(words),U(cap),n1,ids)
            def launch(k,n):
                g=Z((n+63)//64*64);l=Z(64)
                safe(run(queue,k,1,None,C.byref(g),C.byref(l),0,None,None))
            launch(coarse,words)
            surv=U();safe(read(queue,n1,1,0,4,C.byref(surv),0,None,None))
            if surv.value>cap:raise ValueError('overflow: no completeness guarantee')
            s1+=surv.value
            if surv.value:
                bind(fine,p,pb,U(len(tail)),U(sum(1<<j for j in J)),U(bno),ids,surv,n2,output)
                launch(fine,surv.value)
                keep=U();safe(read(queue,n2,1,0,4,C.byref(keep),0,None,None))
                if keep.value:
                    hits=np.empty(keep.value,np.uint32)
                    safe(read(queue,output,1,0,hits.nbytes,hits.ctypes.data,0,None,None))
                    for i in sorted(hits):f.write(str(first+start+int(i))+'\n')
                s2+=keep.value
    print(dict(B=B,first=first,count=count,last=last,maxp=maxp,dense=s1,survivors=s2,device=device,seconds=round(time.monotonic()-started,3)),flush=True)
if __name__=='__main__':sweep(*map(int,sys.argv[1:6]),sys.argv[6])
