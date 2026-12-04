"""Try maximal 404-edge seeds as deletions of 484-edge parents with no 405-edge deletion."""
from itertools import combinations
from pathlib import Path
from collections import Counter
from hashlib import sha256
import ctypes,json,sys
import extend_new as ext
import search as s
R=s.HERE;cat17=ext.project17.cat17;cat18=ext.project17.cat18
callback=ext.project17.call
engine=ctypes.CDLL(str(R/'project404.dll')).from404
engine.argtypes=[ctypes.POINTER(ctypes.c_uint),ctypes.c_longlong,callback];engine.restype=ctypes.c_longlong
def prepare():
    found={};counts=Counter()
    for l in (R/'maximal404-sample.tsv').read_text().splitlines():
        i,w,step,h=l.split();h=int(h,16);raw=cat17.canon(h)
        if raw in found:continue
        assert raw.bit_count()==404 and all(raw&b!=b for b in s.four)
        degree,M=s.structure(raw)
        assert all(raw>>j&1 or (M[a][b]&M[a][c]&M[b][c]) for j,(a,b,c) in enumerate(s.T))
        found[raw]=[i,w,step,sorted(degree)]
    rows=[[format(h,'x'),v] for h,v in found.items()]
    rows.sort(key=lambda r:sha256(r[0].encode()).hexdigest());(R/'maximal404-samples.json').write_text(json.dumps(rows,separators=(',',':')))
    print('maximal 404 canonical seeds',len(rows),flush=True)
def project(raw,cap,expect=None):
    old=cat17.as_set(raw);T=(ctypes.c_uint*289)()
    for t in old:
        for a,b in combinations(t,2):
            c=sum(t)-a-b;T[17*a+b]|=1<<c;T[17*b+a]|=1<<c
    root=cat18.encode(old);models=0;witnesses={};errors=[];control=False
    @callback
    def got(ptr):
        nonlocal models,control
        try:
            rows=tuple(ptr[:17]);models+=1
            if expect is not None:
                if rows==expect:control=True
                return
            L={(i,j) for i,j,_ in ext.project17.pair_ids if rows[i]>>j&1}
            H=old|{(*p,17) for p in L}
            assert len(H)==484 and all(any(t not in H for t in combinations(q,3)) for q in combinations(range(18),4))
            assert min(sum(i in t for t in H) for i in range(18))>=80
            can=cat18.canon(cat18.encode(H));witnesses.setdefault(can,rows)
        except Exception as e:errors.append(e)
    nodes=engine(T,cap,got)
    if errors:raise errors[0]
    return dict(source=format(raw,'x'),complete=nodes>=0,nodes=abs(nodes),models=models,
                children=[format(h,'x') for h in sorted(witnesses)],terminal=[ext.terminal(h) for h in sorted(witnesses)],control=control)
def test():
    model=ext.models[0];raw18=int(model['mask'],16);H=cat18.as_set(raw18)
    a=min(H);b=next(t for t in sorted(H) if set(t).isdisjoint(a));H-={a,b}
    oldset=set(range(18))
    # A vertex in one of the two disjoint deleted edges has degree 80.
    x=a[0];V=sorted(oldset-{x});idx={y:i for i,y in enumerate(V)}
    B={tuple(sorted(idx[v] for v in t)) for t in H if x not in t}
    L=[0]*17
    for t in H:
        if x not in t:continue
        u,v=[idx[y] for y in t if y!=x];L[u]|=1<<v;L[v]|=1<<u
    assert len(B)==404 and sum(m.bit_count() for m in L)==160
    r=project(cat17.encode(B),10000000,tuple(L));assert r['control'];print('recovered independent known positive',r['nodes'],r['models'],flush=True)
def main(cap,limit):
    samples=R/'maximal404-samples.json'
    if not samples.is_file():prepare()
    found=Counter();folder=R/'from404';folder.mkdir(exist_ok=True)
    for i,(raw,origin) in enumerate(json.loads(samples.read_text())[:cap]):
        f=folder/(str(i)+'.json');h=int(raw,16)
        if f.exists():m=json.loads(f.read_text());assert m['source']==raw
        else:m={}
        if not m.get('complete'):
            m=project(h,limit);f.write_text(json.dumps(m,separators=(',',':')))
        found['seeds']+=1;found['complete']+=m['complete'];found['models']+=m['models'];found['classes']+=len(m['children'])
        found.update(q['kind'] for q in m['terminal'])
        if m['children'] or (i+1)%100==0:print(i,dict(found),flush=True)
    print('finished',dict(found),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='control':test()
    else:main(int(sys.argv[1]),int(sys.argv[2]))
