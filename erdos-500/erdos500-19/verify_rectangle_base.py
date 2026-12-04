"""Independent replay of disjoint-triple rectangle packings (standard library only)."""
from itertools import combinations,combinations_with_replacement,permutations
import argparse,gzip,json
from pathlib import Path
def check(path):
    report=json.loads(gzip.decompress(path.read_bytes()));a=report['a'];b=report['b']
    assert not report['unsolved']
    allrows=set(combinations_with_replacement(range(1<<b),a))
    tables=[[sum(((x>>t)&1)<<j for t,j in enumerate(p)) for x in range(1<<b)] for p in permutations(range(b))]
    positive=0;total=0
    for rows,d,cert in report['passes']:
        assert tuple(rows) in allrows
        for transform in tables:allrows.discard(tuple(sorted(transform[x] for x in rows)))
        r=[x.bit_count() for x in rows];c=[a-sum((x>>j)&1 for x in rows) for j in range(b)]
        gap=sum(max(0,t*t-sum(max(0,t-i) for i in r+c)) for t in range(1,min(a,b)))
        assert d==gap and len(cert)==gap
        rect=[]
        for i,k in combinations(range(a),2):
            for j in range(b):
                if not(rows[i]>>j&1) or rows[k]>>j&1:continue
                for l in range(b):
                    if rows[i]>>l&1 or not(rows[k]>>l&1):continue
                    rect.append((i,k,a+j,a+l))
        used=set()
        for idx in cert:
            quad=rect[idx];faces={tuple(sorted(face)) for face in combinations(quad,3)}
            assert not used.intersection(faces);used.update(faces)
        positive+=bool(cert);total+=len(cert)
    assert not allrows
    print('verified',a,b,len(report['passes']),'positive scores',positive,'listed cycles',total)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('files',nargs='+',type=Path);args=parser.parse_args()
    for f in args.files:check(f)
