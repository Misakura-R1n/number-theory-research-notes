"""Generate the second 335-edge deletion from the complete catalogue, if one exists."""
import core15_cache as cache
from itertools import combinations

def independent(candidates,required,size,adj):
    if required.bit_count()>size:return
    for v in range(15):
        if required>>v&1 and adj[v]&required:return
    live=candidates & ~required
    for v in range(15):
        if required>>v&1:live&=~adj[v]
    def grow(pos,k,chosen):
        if not k:
            yield chosen;return
        while pos.bit_count()>=k:
            bit=pos&-pos;pos^=bit
            i=bit.bit_length()-1
            yield from grow(pos&~adj[i],k-1,chosen|bit)
    yield from grow(live,size-required.bit_count(),required)

def multi(parent,de):
    found=set()
    for v,(base,to_old,oldview) in enumerate(cache.PARENTS[parent]):
        count=70-de[v]
        if not 0<=count<=11:continue
        for rows,valency in cache.all_views(base):
            required=0;allowed=32767;good=True
            for k,j in enumerate(to_old):
                diff=70-de[j]-valency[k]
                if diff>1 or valency[k]>11:
                    good=False;break
                if diff==1:required|=1<<k
                if valency[k]==11:allowed&=~(1<<k)
            if not good or required&~allowed:continue
            cross=[g&h for g,h in zip(rows,oldview)]
            initial=None
            for T in independent(allowed,required,count,cross):
                if initial is None:
                    initial=[0]*16
                    for a in range(15):
                        initial[to_old[a]]=sum(1<<to_old[b] for b in range(15) if rows[a]>>b&1)
                result=initial.copy()
                for i,j in enumerate(to_old):
                    if T>>i&1:
                        result[v]|=1<<j;result[j]|=1<<v
                found.add(tuple(result))
    return found
