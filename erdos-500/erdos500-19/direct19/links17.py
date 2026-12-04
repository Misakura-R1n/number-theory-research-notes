from pathlib import Path
from itertools import combinations
from time import perf_counter
from collections import Counter
import ctypes,sys
D=Path(__file__).resolve().parent
T=list(combinations(range(17),3));P=list(combinations(range(17),2));PI={p:i for i,p in enumerate(P)}
CB=ctypes.CFUNCTYPE(None,ctypes.POINTER(ctypes.c_uint))
def run(mask,q,cap):
    old={t for j,t in enumerate(T) if mask>>j&1};tab=(ctypes.c_uint*289)()
    for a,b,c in old:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):tab[17*i+j]|=1<<k;tab[17*j+i]|=1<<k
    method=ctypes.CDLL(str(D/'smaller_links.dll')).enumerate18
    method.argtypes=[ctypes.c_int,ctypes.POINTER(ctypes.c_uint),ctypes.c_longlong,CB];method.restype=ctypes.c_longlong
    counts=Counter();maxs=set()
    @CB
    def record(ptr):
        rows=ptr[:17];counts['all']+=1
        gap=0
        for a,b in P:
            if rows[a]>>b&1:continue
            if rows[a]&rows[b]&tab[a*17+b]==0:
                gap+=1
                if gap>1:break
        counts['addable_'+str(gap)]+=1
        if gap==0:maxs.add(sum(1<<j for j,(a,b) in enumerate(P) if rows[a]>>b&1))
    start=perf_counter();nodes=method(405+q,tab,cap,record)
    return nodes,dict(counts),round(perf_counter()-start,3),maxs
if __name__=='__main__':
    i,q,cap=map(int,sys.argv[1:]);s=Path('../high16-seeds/level-17-high16.txt').read_text().splitlines()[i]
    steps,res,secs,mx=run(int(s,16),q,cap);print(i,q,steps,res,secs)
