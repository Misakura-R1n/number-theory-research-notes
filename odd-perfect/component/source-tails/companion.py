"""Exhaust one-/two-prime extensions of published small-negative-defect squarefree supports."""
import json
import math
import re
import subprocess
from collections import Counter
from sympy import factorint, divisors

from check import DEFECTS, GP, HERE, OEIS, audit, get, proven_prime


def certified_factor(n):
    if n.bit_length() < 125:
        factors = {int(p): int(e) for p,e in factorint(n).items()}
    else:
        code = f'f=factor({n});for(i=1,matsize(f)[1],print(f[i,1]," ",f[i,2]))\n'
        out = subprocess.run([GP, '-fq'],
                             input=code.encode('ascii'),check=True,capture_output=True)
        factors = dict(map(lambda x: tuple(map(int,x.split())), out.stdout.decode('ascii').splitlines()))
    assert math.prod(p**e for p,e in factors.items()) == n
    assert all(proven_prime(p) for p in factors)
    return factors


def main():
    sources = {}
    roots = set()
    for key in ['A050474','A039777','A392283']:
        data = get(OEIS+key[:4]+'/'+key+'.seq',key+'.seq',sources).decode()
        values = ''.join(x.split(' ',2)[2] for x in data.splitlines() if x[:2] in ('%S','%T','%U'))
        candidates = {int(s) for s in values.strip(',').split(',')}
        for line in data.splitlines():
            if 'Some large terms:' in line:
                candidates.update(map(int,re.findall(r'\d{15,}',line)))
        for a in candidates:
            if a < 3 or a%2 == 0:
                continue
            factors = certified_factor(a)
            if max(factors.values()) == 1 and 2*math.prod(p-1 for p in factors)-a in (1,3):
                roots.add(a)
    roots = sorted(roots)
    completed = []
    factors_certified = 0
    for a in roots:
        fac = certified_factor(a)
        c = 2*math.prod(p-1 for p in fac)
        d = c-a
        for delta in sorted(DEFECTS):
            common = math.gcd(c,d)
            if delta % common:
                continue
            one, rem = divmod(c-delta,d)
            if rem == 0 and one not in fac and one > 2 and proven_prime(one):
                completed.append(dict(root=a, tail=[one], result=audit([*fac, one], delta)))
            b = (c*a-d*delta)//common**2
            assert b > 0
            fb = certified_factor(b)
            factors_certified += 1
            # ((d*p-c)/common)*((d*q-c)/common)=b. Enumerate both signs.
            ds = [1]
            for prime,exp in fb.items():
                ds = [v*prime**i for v in ds for i in range(exp+1)]
            for magnitude in ds:
                for u in [magnitude,-magnitude]:
                    p,rp = divmod(c+common*u,d)
                    q,rq = divmod(c+common*(b//u),d)
                    if rp or rq:
                        continue
                    if not 2 < p < q or p in fac or q in fac:
                        continue
                    if proven_prime(p) and proven_prime(q):
                        completed.append(dict(root=a, tail=[p,q], result=audit([*fac,p,q],delta)))
    raw = get('https://oeis.org/A378987/b378987.txt', 'b378987.txt', sources).decode()
    counts = Counter()
    selected = []
    for line in raw.splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        i, value = map(int, line.split())
        assert i == counts['odd_values']+1
        counts['odd_values'] += 1
        n = 2*i-1
        if -value not in DEFECTS:
            continue
        factors = factorint(n)
        if any(e != 1 for e in factors.values()):
            continue
        selected.append(audit(factors, -value))
    report = dict(sources=sources, companion_anchors=roots,
                  completely_factored_integers=factors_certified, completions=completed,
                  all_odd_first_terms=dict(counts), squarefree_matches=selected)
    (HERE/'companion-audit.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    for name,rows in [('companion',[v['result'] for v in completed]),('odd interval',selected)]:
        print(name, len(rows), Counter(x['delta'] for x in rows),
              sum(x['passes_necessary'] for x in rows), sum(x['possible'] for x in rows))
    print('completely factored integers', factors_certified)


if __name__ == '__main__':
    main()
