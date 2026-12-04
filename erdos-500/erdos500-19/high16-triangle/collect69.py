from pathlib import Path
import sys,ctypes
from time import perf_counter
from itertools import combinations
sys.path.insert(0,str(Path('../fixed-extremal-18').resolve()))
import core15_cache as cache
from classified_links import independent
CB=ctypes.CFUNCTYPE(None,ctypes.POINTER(ctypes.c_uint))
T=list(combinations(range(16),3));P=list(combinations(range(16),2))
def all_links(i,cap):
    mask=int(Path('../../erdos500-17/level-16.txt').read_text().splitlines()[i],16)
    E=[t for j,t in enumerate(T) if mask>>j&1];d=[sum(v in t for t in E) for v in range(16)]
    links=set()
    def add(rows):
        links.add(sum(1<<j for j,(a,b) in enumerate(P) if rows[a]>>b&1))
    @CB
    def save(ptr):add(ptr[:16])
    t=perf_counter()
    for v,(shared,old,l0) in enumerate(cache.PARENTS[i]):
        need=69-d[v]
        if not 0<=need<=15:continue
        for ln,ld in cache.all_views(shared):
            force=0
            for k,j in enumerate(old):
                gap=69-d[j]-ld[k]
                if gap>1:break
                if gap==1:force|=1<<k
            else:
                common=[a&b for a,b in zip(ln,l0)];base=None
                for S in independent((1<<15)-1,force,need,common):
                    if base is None:
                        base=[0]*16
                        for k,j in enumerate(old):base[j]=sum(1<<b for r,b in enumerate(old) if ln[k]>>r&1)
                    rr=base.copy()
                    for k,j in enumerate(old):
                        if S>>k&1:rr[v]|=1<<j;rr[j]|=1<<v
                    add(rr)
    glued=len(links);t1=perf_counter()
    tab=(ctypes.c_uint*256)()
    for ttt in E:
        for x,y in combinations(ttt,2):
            z=next(t for t in ttt if t!=x and t!=y);tab[16*x+y]|=1<<z;tab[16*y+x]|=1<<z
    func=ctypes.CDLL(str(Path('unique69.dll').resolve())).collect
    func.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_uint),ctypes.c_longlong,CB]
    func.restype=ctypes.c_longlong
    nodes=func((ctypes.c_int*16)(*d),tab,cap,save)
    print(i,'glued',glued,'s',round(t1-t,3),'unique',len(links)-glued,'s',round(perf_counter()-t1,3),'nodes',nodes,flush=True)
    if nodes>=0:
        dst=Path('full69');dst.mkdir(exist_ok=True)
        with (dst/f'{i:04d}.bin').open('wb') as out:
            for h in sorted(links):assert h.bit_count()==69;out.write(h.to_bytes(15,'little'))
    return nodes
if __name__=='__main__':
    cache.load();all_links(int(sys.argv[1]),int(sys.argv[2]))
