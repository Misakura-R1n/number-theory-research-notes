"""Generate new 405-edge cores by exact local trades, checking every new canonical graph."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from time import monotonic
import json,sys
HERE=Path(__file__).resolve().parent;BASE=HERE.parent
sys.path.insert(0,str(BASE))
from trade_components import Catalogue

cat=Catalogue(17);T=list(combinations(range(17),3));idx={t:i for i,t in enumerate(T)}
four=[sum(1<<idx[t] for t in combinations(q,3)) for q in combinations(range(17),4)]
old=[int(l,16) for l in (BASE/'direct19/seeds17.txt').read_text().splitlines()]
fixed=set(old)
def structure(raw):
    deg=[0]*17;pairs=[[0]*17 for _ in range(17)]
    for i,t in enumerate(T):
        if not (raw>>i&1):continue
        for a,b in combinations(t,2):
            c=next(x for x in t if x not in (a,b));pairs[a][b]|=1<<c;pairs[b][a]|=1<<c
        for x in t:deg[x]+=1
    return deg,pairs
def save(raw,source,added,removed,known,out):
    got=cat.canon(raw)
    if got in known:return False
    assert got.bit_count()==405 and all(got&b!=b for b in four)
    degrees,_=structure(got);assert min(degrees)>=71
    assert raw==((source&~sum(1<<i for i in removed))|sum(1<<i for i in added))
    data=dict(mask=format(got,'x'),source=format(source,'x'),added=added,removed=removed,degree=sorted(degrees),foursets=len(four))
    with out.open('a') as f:f.write(json.dumps(data,separators=(',',':'))+'\n')
    known.add(got)
    return True
def sequence(raw,arity=1):
    deg,M=structure(raw)
    too_low={x for x in range(17) if deg[x]<71}
    if len(too_low)>3*arity:return
    changes=[]
    for j,(a,b,c) in enumerate(T):
        if raw>>j&1:continue
        n=M[a][b]&M[a][c]&M[b][c];count=n.bit_count()
        assert count>0
        if count>arity:continue
        blocks=[]
        while n:
            bit=n&-n;n-=bit;v=bit.bit_length()-1
            blocks.append(tuple(idx[tuple(sorted((x,y,v)))] for x,y in ((a,b),(a,c),(b,c))))
        changes.append((j,blocks))
    if arity==1:
        for j,blocks in changes:
            for h in blocks[0]:
                touched=set(T[j])|set(T[h])|too_low
                if all(deg[u]+(u in T[j])-(u in T[h])>=71 for u in touched):
                    yield [j],[h]
        return
    # All genuine two-for-two trades. A full direct fourset check below handles interactions
    # in which the two additions share a pair and jointly create a new tetrahedron.
    for (j,bj),(k,bk) in combinations(changes,2):
        if not too_low<=set(T[j])|set(T[k]):continue
        clauses=bj+bk;choices=set()
        for h in clauses[0]:
            remaining=[c for c in clauses if h not in c]
            if not remaining:
                # One removed edge would allow both additions unless they jointly create a tetrahedron.
                # Any such new tetrahedron must include j and k and one further original face.
                x=set(T[j]);y=set(T[k])
                if len(x|y)!=4:continue
                allowed=[idx[t] for t in combinations(sorted(x|y),3) if idx[t] not in (j,k,h)]
            else:allowed=remaining[0]
            for l in allowed:
                if l!=h and all(h in c or l in c for c in clauses):choices.add(tuple(sorted((h,l))))
        for h,l in choices:
            touched=set(T[j])|set(T[k])|set(T[h])|set(T[l])|too_low
            if any(deg[u]+(u in T[j])+(u in T[k])-(u in T[h])-(u in T[l])<71 for u in touched):continue
            x=set(T[j]);y=set(T[k])
            if len(x|y)==4:
                q=[idx[t] for t in combinations(sorted(x|y),3)]
                if all(i in (j,k) or (i not in (h,l) and raw>>i&1) for i in q):continue
            yield [j,k],[h,l]
def main(arity,start,stop,breadth):
    out=HERE/'new.jsonl';seen=set(old);extra=[]
    if out.is_file():
        for l in out.read_text().splitlines():
            q=int(json.loads(l)['mask'],16);assert q not in seen;seen.add(q);extra.append(q)
    src=(old+extra)[start:stop];n=0;trades=0;t=monotonic();progress=HERE/f'round-{arity}-{start}-{stop}.jsonl'
    done={}
    if progress.is_file():
        for l in progress.read_text().splitlines():
            r=json.loads(l);done[int(r['seed'],16)]=r
    for i,raw in enumerate(src,start):
        if raw in done:continue
        passed=0;new=0
        for add,rem in sequence(raw,arity):
            passed+=1;h=(raw&~sum(1<<v for v in rem))|sum(1<<v for v in add)
            if save(h,raw,add,rem,seen,out):new+=1;n+=1
        trades+=passed
        with progress.open('a') as f:f.write(json.dumps(dict(i=i,seed=format(raw,'x'),models=passed,discoveries=new),separators=(',',':'))+'\n')
        if new and n<=30:print('new',i,new,'total',n,flush=True)
        if n>=breadth:break
    print('round',arity,start,stop,'new',n,'local trades',trades,'seconds',round(monotonic()-t,2),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
