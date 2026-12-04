"""Independent standard-library verifier of a sparse lifting construction."""
from math import isqrt
from pathlib import Path
import argparse,json


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def check(path,full,forbidden):
    construction=json.loads(path.read_text())
    seed=(path.parent/construction['seed']).read_text().splitlines()
    L,mode,n=map(int,seed[0].split());assert mode in ((0,) if full else (1,2))
    if mode==2:L*=2
    used={}
    def accept(m,r,L):
        assert m>=(4 if full else 2) and m not in used and m not in forbidden and 0<=r<m and L%m==0
        assert prime(m+1 if full else 2*m+1)
        used[m]=r
    alive=set(range(L))
    for line in seed[1:]:
        m,r=map(int,line.split());accept(m,r,L);alive.difference_update(range(r,L,m))
    assert len(alive)==n
    trace=[n]
    for step in construction['stages']:
        q=step['q'];N=L*q
        assert prime(q) and N==step['period'] and len(alive)==step['before']
        alive={x+t*L for x in alive for t in range(q)}
        assert len(alive)==step['lifted']
        for m,r in step['classes']:
            accept(m,r,N);alive={x for x in alive if x%m!=r}
        assert len(alive)==step['after'];L=N;trace.append(len(alive))
    assert len(alive)==construction['remaining']
    print('period',L,'distinct moduli',len(used),'residual counts',trace,'remaining',len(alive))
    return used,alive


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('path',type=Path);a.add_argument('--full',action='store_true');a.add_argument('--ban',type=int,nargs='*',default=[])
    o=a.parse_args();check(o.path,o.full,set(o.ban))
