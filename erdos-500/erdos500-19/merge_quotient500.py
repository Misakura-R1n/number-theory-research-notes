from itertools import combinations,permutations
from math import comb
from pathlib import Path
K=5
pairs=list(combinations(range(K),2));triples=list(combinations(range(K),3));perms=list(permutations(range(K)))
def criterion(code,m):
    A=set()
    for n,(i,j) in enumerate(pairs):
        s=code//3**n%3
        if s:A.add((i,j) if s==1 else (j,i))
    E={t for n,t in enumerate(triples) if m>>n&1}
    coeff=[]
    for i,j in pairs:
        c=[int((i,h) in A)+int((j,h) in A)-2*int(tuple(sorted((i,j,h))) in E) for h in range(K)]
        c[i]=-int((i,j) in A);c[j]=-int((j,i) in A);offset=int((i,j) in A or (j,i) in A)
        coeff.append((c,offset))
    hits=[]
    for u,p in enumerate(perms):
        for c,offset in coeff:
            total=0
            for v in reversed(p):
                total+=c[v]
                if total<0:break
            else:
                if total+offset>=0:break
        else:hits.append(u)
    return hits
if __name__=='__main__':
    reps=[tuple(map(int,s.split())) for s in Path('saturated-5-reps.txt').read_text().splitlines()]
    text=[];fixed=0
    for t,m in reps:
        unresolved=criterion(t,m)
        if not unresolved:fixed+=1
        text.extend(f'{t} {m} {j}\n' for j in unresolved)
    Path('five-after-merge.txt').write_text(''.join(text))
    print('full orbits removed',fixed,'remaining chambers',len(text),'of',len(perms)*len(reps))

