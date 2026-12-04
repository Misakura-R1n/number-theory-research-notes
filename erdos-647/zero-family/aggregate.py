import ast
from collections import Counter, defaultdict
import json
from math import lcm
from pathlib import Path
from scan import ROOT


def divisible_union(lo, hi, bases):
    reduced = []
    for b in sorted(set(bases)):
        if all(b % a for a in reduced):
            reduced.append(b)
    coeff = {}
    for b in reduced:
        delta = Counter({b: 1})
        for a, m in coeff.items():
            delta[lcm(a, b)] -= m
        for a, m in delta.items():
            coeff[a] = coeff.get(a, 0) + m
    return sum(m * (hi // a - (lo - 1) // a) for a, m in coeff.items())


def distinct_count(rows):
    events = defaultdict(Counter)
    for row in rows:
        b, start, count = row['B'], row['first_t'], row['count']
        events[b * start][b] += 1
        events[b * (start + count - 1) + 1][b] -= 1
    active, total, prev = Counter(), 0, 0
    for x, change in sorted(events.items()):
        total += divisible_union(prev, x - 1, [b for b, n in active.items() if n])
        active.update(change)
        assert all(n >= 0 for n in active.values())
        prev = x
    assert not any(active.values())
    return total


def sanity_check():
    import random
    rng = random.Random(647)
    for i in range(100):
        rows = [dict(B=rng.randint(1, 25), first_t=rng.randint(1, 30), count=rng.randint(1, 40))
                for _ in range(rng.randrange(1, 20))]
        brute = {r['B'] * t for r in rows for t in range(r['first_t'],r['first_t'] + r['count'])}
        assert distinct_count(rows) == len(brute)


def report(rows):
    hits = {}
    for row in rows:
        for h in row['hits']:
            j = h.get('first_failing_shift')
            assert j is not None, 'candidate requires further verification'
            assert hits.setdefault(h['n'], j) == j
    best = max((j-1, n) for n, j in hits.items()) if hits else None
    return dict(blocks=len(rows), parameter_instances=sum(x['count'] for x in rows),
                distinct_integers=distinct_count(rows), minimum=min(x['B']*x['first_t'] for x in rows),
                maximum=max(x['B']*(x['first_t']+x['count']-1) for x in rows),
                distinct_exact_prime_tuple_hits=len(hits),
                longest_certified_prefix_among_survivors=best,
                first_failure_histogram=dict(sorted(Counter(hits.values()).items())),
                block_labels=[x['label'] for x in rows])


if __name__ == '__main__':
    sanity_check()
    rows = []
    for f in sorted(ROOT.glob('*-results.json')):
        j = json.loads(f.read_text())
        if isinstance(j, dict) and 'first_t' in j and 'mandatory_prime_shifts' in j:
            rows.append(j)
    all_report=report(rows)
    gpu=[x for x in rows if x['label'].startswith(('gpu-', 'far-'))]
    result = dict(all_logged_native_blocks=all_report, gpu_only=report(gpu))
    (ROOT/'union-report.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
    for kind,value in result.items():
        print(kind,{k:v for k,v in value.items() if k!='block_labels'})
