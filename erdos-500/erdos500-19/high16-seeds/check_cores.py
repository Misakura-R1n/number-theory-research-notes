from seeds import *
from itertools import chain

def compare(i,mask):
    E={t for j,t in enumerate(T16) if mask>>j&1}
    d=[sum(v in t for t in E) for v in range(16)]
    miss=[t for t in T16 if t not in E]
    graph=igraph.Graph(n=16+len(miss),edges=[(v,16+j) for j,t in enumerate(miss) for v in t])
    colors=[0]*16+[1]*len(miss)
    def group(color):
        gen=[tuple(p[:16]) for p in graph.automorphism_group(color=color)]
        for p in gen:
            assert sorted(p)==list(range(16)) and {tuple(sorted(p[v] for v in t)) for t in E}==E
        return gen
    gen=group(colors);seen=set();gv=[]
    for v in range(16):
        if v in seen:continue
        orbit=[v];seen.add(v)
        for x in orbit:
            for p in gen:
                if p[x] not in seen:seen.add(p[x]);orbit.append(p[x])
        color=colors.copy();color[v]=2
        sg=group(color);assert all(p[v]==v for p in sg)
        gv.append([v,len(sg),*chain.from_iterable(sg)])
    piv=[len(gv),*chain.from_iterable(gv)]
    data=(ctypes.c_uint*256)()
    for a,b,c in E:
        for x,y,z in ((a,b,c),(a,c,b),(b,c,a)):
            data[x*16+y]|=1<<z;data[y*16+x]|=1<<z
    hits=set()
    @CB
    def save(ptr):hits.add(tuple(ptr[:16]))
    fn=ctypes.CDLL(str(HERE/"check_pivots.dll")).check_full
    ints=ctypes.POINTER(ctypes.c_int)
    fn.argtypes=[ints,ctypes.POINTER(ctypes.c_uint),ints,CB];fn.restype=None
    fn((ctypes.c_int*16)(*d),data,(ctypes.c_int*len(piv))(*piv),save)
    queue=list(hits)
    @lru_cache(None)
    def moved(k,mask):return sum(1<<gen[k][v] for v in range(16) if mask>>v&1)
    for rows in queue:
        for k,p in enumerate(gen):
            h=[0]*16
            for j,m in enumerate(rows):h[p[j]]=moved(k,m)
            t=tuple(h)
            if t not in hits:hits.add(t);queue.append(t)
    single=direct(d,E,True); multi=split_links(i,d)
    assert hits==single|multi and not single&multi
    print(i,len(single),len(multi),len(hits),flush=True)
    return dict(i=i,single=len(single),multiple=len(multi),raw=len(hits))

if __name__=="__main__":
    ids=list(map(int,sys.argv[1:]))
    cache.load();masks=[int(l,16) for l in FILE.read_bytes().splitlines()]
    output=[]
    for i in ids:
        output.append(compare(i,masks[i]))
        name=HERE/("check-"+"-".join(map(str,ids))+".json")
        name.write_text(json.dumps(output,indent=2),encoding="utf8")
