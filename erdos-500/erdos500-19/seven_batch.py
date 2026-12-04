from itertools import combinations
from pathlib import Path
from math import comb
import subprocess, sys, json
root=Path(__file__).resolve().parent
def parts(n,k,cap):
    if not k:
        if n==0:yield ()
        return
    for j in range((n+k-1)//k,min(cap,n-k+1)+1):
        for other in parts(n-j,k-1,j):yield (j,)+other

def turan(n):
    a,b,c=n//3,(n+1)//3,(n+2)//3
    return a*b*c+comb(a,2)*b+comb(b,2)*c+comb(c,2)*a

def validate(row):
    w=row[:7];goal,found,cores,graphs,visited,mask=row[7:13];arcs=row[13:]
    assert len(arcs)==7
    if not found:return
    types=list(combinations(range(7),3))
    selected={e for j,e in enumerate(types) if mask>>j&1}
    vertices=[(i,j) for i,size in enumerate(w) for j in range(size)]
    def inside(v):
        i,j=v;a=w[i]//3;b=(w[i]+1)//3
        return 0 if j<a else 1 if j<a+b else 2
    edges=set()
    for e in combinations(vertices,3):
        c=tuple(v[0] for v in e)
        if c[0]==c[2]:
            bag=[inside(v) for v in e];ii=c[0]
            ok=not arcs[ii] and (len(set(bag))==3 or any(bag.count(a)==2 and (a+1)%3 in bag for a in range(3)))
        elif c[0]==c[1]:
            ok=arcs[c[0]]>>c[2]&1
        elif c[1]==c[2]:
            ok=arcs[c[1]]>>c[0]&1
        else:
            ok=c in selected
        if ok:edges.add(e)
    assert len(edges)>=goal,(row,len(edges))
    assert all(any(e not in edges for e in combinations(q,3)) for q in combinations(vertices,4))

if __name__=='__main__':
    n=int(sys.argv[1]);goal=turan(n)+int(sys.argv[2]);out=root/f'seven-{n}-{goal}'
    out.mkdir(exist_ok=True);cases=list(parts(n,7,n))
    for w in cases:
        target=out/('-'.join(map(str,w))+'.txt')
        if not target.exists():
            subprocess.run([str(root/'seven_quotient.exe'),*map(str,w),str(goal),str(target)],stdout=subprocess.DEVNULL,check=True)
        row=list(map(int,target.read_text().split()));assert tuple(row[:7])==w and row[7]==goal
        validate(row)
        if row[8] and goal>turan(n):print(row,flush=True);break
    else:
        rows=[list(map(int,f.read_text().split())) for f in out.glob('*.txt')]
        print(dict(order=n,goal=goal,partitions=len(rows),found=sum(r[8] for r in rows),graphs=sum(r[10] for r in rows)),flush=True)
