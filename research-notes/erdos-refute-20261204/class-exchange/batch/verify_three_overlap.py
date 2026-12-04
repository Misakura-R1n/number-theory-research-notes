"""Stand-alone proof of the 34-class paired construction and its three repeated labels."""
from math import lcm,isqrt
from pathlib import Path
from collections import Counter

DIR=Path(__file__).resolve().parent
def check(filename):
    rows=[tuple(map(int,x.split())) for x in (DIR/filename).read_text().splitlines()]
    used={m for m,r in rows};assert len(rows)==len(used)
    assert all(m>=2 and 0<=r<m and all((2*m+1)%p for p in range(2,isqrt(2*m+1)+1)) for m,r in rows)
    q=lcm(*used);assert all(any((x-r)%m==0 for m,r in rows) for x in range(q))
    return rows,q

def main():
    a,qa=check('nine-transfer-half.txt');b,qb=check('bundles-a4kill8-half.txt')
    whole=[(2*m,2*r) for m,r in a]+[(2*m,2*r+1) for m,r in b];c=Counter(m for m,r in whole)
    assert sorted(m for m,n in c.items() if n>1)==[4,6,12] and max(c.values())==2
    L=2*lcm(qa,qb);assert all(any((x-r)%m==0 for m,r in whole) for x in range(L))
    print('complete half-covers',len(a),qa,len(b),qb,'whole period',L,'classes',len(whole),'distinct labels',len(c),'repeated',sorted(m for m,n in c.items() if n>1))

if __name__=='__main__':main()
