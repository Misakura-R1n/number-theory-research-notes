"""Check every exceptional-color lower bound using integer arithmetic, without SciPy."""
import json,sys
from pathlib import Path
from itertools import combinations
from math import comb
from collections import Counter
R=Path(__file__).resolve().parent
tr=list(combinations(range(16),3));pr=list(combinations(range(16),2))

def main(i):
    h=int((R/'../../erdos500-17/level-16.txt').read_text().splitlines()[i],16)
    E=[t for j,t in enumerate(tr) if h>>j&1];degree=[sum(x in t for t in E) for x in range(16)];results={}
    for s in ((4,4,9),(4,5,8),(4,6,7),(5,5,7),(5,6,6)):
        lab=''.join(map(str,s));fn=R/'color-covers'/f'special-{i}-{lab}.jsonl'
        if not fn.is_file():continue
        rows={}
        for line in fn.read_text().splitlines():
            r=json.loads(line);rows[tuple(r[:4])]=r
        stat=Counter();mass=0
        for (z,A,B,C),r in rows.items():
            assert z.bit_count()==1 and (A|B|C|z)==65535 and sum(x.bit_count() for x in (A,B,C,z))==16
            assert sorted([(A|z).bit_count(),(B|z).bit_count(),C.bit_count()])==list(s)
            stat[r[5]]+=1;mass+=r[4]
            if r[5]!='linear':continue
            weights=dict(r[6]);assert all(0<=j<len(E)+16 and w>0 for j,w in weights.items())
            v=[weights.get(len(E)+x,0) for x in range(16)];cost=0;capacity=dict.fromkeys(pr,0);special=z.bit_length()-1
            for j,t in enumerate(E):
                w=weights.get(j,0)
                if not w:continue
                if special in t:k=1+int(all((C>>u&1) for u in t if u!=special))
                else:k=int(any(all(not (group>>u&1) for u in t) for group in (A,B,C)))
                cost+=k*w
                for pair in combinations(t,2):capacity[pair]+=w
            assert all(capacity[p]<=65536+v[p[0]]+v[p[1]] for p in pr)
            for x in range(16):
                star=degree[x]-58+C.bit_count() if x==special else degree[x]-57+bool(C>>x&1)
                cost-=v[x]*star
            assert cost>(33+C.bit_count())*65536
        expected=0
        for n in set(s):
            other=list(s);other.remove(n);expected+=16*comb(15,n)*comb(15-n,other[0]-1)
        results[lab]=dict(orbits=len(rows),multiplicity=mass,expected=expected,verdicts=stat,covered=mass==expected and not stat['pending'])
    print(json.dumps(results,separators=(',',':')))
    return results
if __name__=='__main__':main(int(sys.argv[1]))
