from pathlib import Path
import ctypes as C, importlib.util, math, random, sys, time
import numpy as np
ROOT=Path(__file__).resolve().parent
def load0():
    s=importlib.util.spec_from_file_location('osieve',ROOT/'zero-gpu.py')
    o=importlib.util.module_from_spec(s);s.loader.exec_module(o);return o
o=load0()
class Fermat:
    def __init__(self):
        plat=o.P();o.safe(o.getPlatforms(1,C.byref(plat),None))
        dev=o.P();o.safe(o.getDevices(plat,4,1,C.byref(dev),None))
        self.ctx=o.mkCtx(None,1,C.byref(dev),None,None,C.byref(o.err));o.safe(o.err.value)
        self.queue=o.mkQueue(self.ctx,dev,0,C.byref(o.err));o.safe(o.err.value)
        src=C.c_char_p((ROOT/'fermat-gpu.cl').read_bytes())
        prg=o.mkPrg(self.ctx,1,C.byref(src),None,C.byref(o.err));o.safe(o.err.value)
        res=o.build(prg,1,C.byref(dev),b'-cl-std=CL1.2',None,None)
        if res:
            log=C.create_string_buffer(8192);o.getLog(prg,dev,0x1183,len(log),log,None);raise ValueError(log.value)
        self.k=o.mkK(prg,b'fermat2',C.byref(o.err));o.safe(o.err.value)
        self.free=o.proto('clReleaseMemObject',o.I,o.P)
    def flags(self,ns):
        if not ns:return []
        assert all(1<n<2**128 and n%2 for n in ns)
        oned=np.frombuffer(b''.join(((1<<128)%n).to_bytes(16,'little') for n in ns),np.uint32)
        mod=np.frombuffer(b''.join(n.to_bytes(16,'little') for n in ns),np.uint32)
        n=len(ns);out=np.empty(n,np.uint8)
        buf=[o.alloc(self.ctx,mod.nbytes,mod),o.alloc(self.ctx,oned.nbytes,oned),o.alloc(self.ctx,n)]
        try:
            o.bind(self.k,buf[0],buf[1],o.U(n),buf[2]);g=o.Z((n+63)//64*64);l=o.Z(64)
            o.safe(o.run(self.queue,self.k,1,None,C.byref(g),C.byref(l),0,None,None))
            o.safe(o.read(self.queue,buf[2],1,0,n,out.ctypes.data,0,None,None))
            return out
        finally:
            for q in buf:o.safe(self.free(q))

def check():
    import sympy as s
    rng=random.Random(647)
    ns=list(range(3,20000,2))
    for bits in (32,33,64,65,96,97,127,128):
        ns += [(rng.getrandbits(bits)|1|(1<<(bits-1))) for _ in range(300)]
        ns += [int(s.prevprime(2**bits-i)) for i in range(1,1000,19)]
        ns += [int(s.nextprime((1<<(bits-1))+rng.randint(1,1<<30))) for i in range(50)]
    ns += [3215031751,341550071728321,3825123056546413051,3317044064679887385961981]
    a=Fermat();flags=a.flags(ns)
    assert all(bool(f)==(pow(2,n-1,n)==1) for n,f in zip(ns,flags))
    print('cross-checked Python exact modular powers for',len(ns),'values')
if __name__=='__main__':check()
