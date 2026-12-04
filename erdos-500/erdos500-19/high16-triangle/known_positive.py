from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import os,sys,json
sys.path.insert(0,str(Path(os.environ['TEMP'])/'erdos500-graph-runtime'))
import igraph
ts16=list(combinations(range(16),3));ts18=list(combinations(range(18),3));tab=Path('../../erdos500-17/level-16.txt').read_text().splitlines()
num={int(s,16):i for i,s in enumerate(tab)}
groups=[]
for s in Path('aut16.txt').read_text().splitlines():
    t=list(map(int,s.split()));groups.append([t[1+16*i:17+16*i] for i in range(t[0])])
def image(ms,p):return sum(1<<p[i] for i in range(16) if ms>>i&1)
case=defaultdict(list)
for j,raw in enumerate(Path('../closure405/round-000-parents-485.txt').read_text().splitlines()):
    mask=int(raw,16);d=[0]*18;c=Counter();E={t for i,t in enumerate(ts18) if mask>>i&1}
    for t in E:
        for x in t:d[x]+=1
        for p in combinations(t,2):c[p]+=1
    for (a,b),r in c.items():
        if r!=12 or d[a]!=81 or d[b]!=81:continue
        vv=[i for i in range(18) if i not in (a,b)]
        B={t for t in ts16 if tuple(vv[x] for x in t) in E}
        missing=[t for t in ts16 if t not in B]
        g=igraph.Graph(16+len(missing),[(v,16+i) for i,t in enumerate(missing) for v in t])
        p=g.canonical_permutation(color=[0]*16+[1]*len(missing))[:16];inv={v:i for i,v in enumerate(p)}
        old={tuple(sorted(inv[x] for x in t)) for t in B};h=sum(1<<i for i,t in enumerate(ts16) if t in old)
        i=num[h];T=sum(1<<inv[z] for z,x in enumerate(vv) if tuple(sorted((a,b,x))) not in E)
        orbit=[T];seen={T}
        for m in orbit:
            for p in groups[i]:
                n=image(m,p)
                if n not in seen:seen.add(n);orbit.append(n)
        case[i,min(seen)].append([j,a,b])
print('distinct input cases',len(case),'parent pairs',sum(map(len,case.values())),'seeds',len({i for i,t in case}))
Path('known-485-projections.json').write_text(json.dumps([[i,t,val] for (i,t),val in sorted(case.items())],separators=(',',':')))
