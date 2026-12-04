"""Check squarefree R=d*m with Carmichael cofactor m and prime target difference d."""
import json
import math
from collections import Counter
from sympy import factorint
from check import HERE, OEIS, audit, get, proven_prime


def main():
    sources = {}
    key = 'A339818'
    get(OEIS+key[:4]+'/'+key+'.seq', key+'.seq', sources)
    data = get('https://oeis.org/'+key+'/b339818.txt','b339818.txt',sources).decode()
    counts = Counter()
    matches = []
    for line in data.splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        idx, m = map(int,line.split())
        assert idx == counts['tested_cofactors']+1
        counts['tested_cofactors']+=1
        factors = list(map(int,factorint(m)))
        assert math.prod(factors)==m and all(proven_prime(q) for q in factors)
        assert all((m-1)%(q-1)==0 for q in factors)
        phi = math.prod(q-1 for q in factors)
        assert (m-1) % (phi & -phi) == 0
        for d in [3,5,7,11]:
            if d not in factors and 2*(d-1)*phi == d*(m-1):
                matches.append(audit(factors+[d],d))
    out=dict(sources=sources,domain='Carmichael cofactors m < 2^64 listed in A339818',counts=counts,matches=matches)
    (HERE/'carmichael-tail-result.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(counts,[(x['radical'],x['delta'],x['possible'])for x in matches])


if __name__ == '__main__':
    main()
