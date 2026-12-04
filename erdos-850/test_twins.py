"""Test both ways of extending known smooth twins to a length-three radical collision."""
from collections import Counter, defaultdict
from itertools import combinations
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
data = (HERE / 'all200twins.txt').read_bytes()
assert hashlib.md5(data).hexdigest() == '7bab2e21b5e33f6194e56d13f171fb13'
primes = [p for p in range(2, 201) if all(p % d for d in range(2, isqrt(p)+1))]


def signature(value):
    mask = 0
    for i, prime in enumerate(primes):
        if value % prime == 0:
            mask |= 1 << i
            while value % prime == 0:
                value //= prime
    assert value == 1
    return mask


def supported_by(value, support):
    if value == 0:
        return support == 1
    while (factor := gcd(value, support)) > 1:
        value //= factor
    return value == 1


def same_support(x, y):
    if x == 0 or y == 0:
        return max(x,y) <= 1
    return supported_by(x,y) and supported_by(y,x)


groups = defaultdict(list)
smoothness = Counter()
last = 0
for line in data.splitlines():
    x = int(line)
    assert x > last
    last = x
    a, b = signature(x), signature(x+1)
    groups[a,b].append(x)
    smoothness[primes[(a|b).bit_length()-1]] += 1

two, three = [], []
for (a,b), values in groups.items():
    for x,y in combinations(values,2):
        two.append((primes[(a|b).bit_length()-1],x,y))
        for i in [-1,2]:
            if same_support(x+i,y+i):
                three.append((x-1,y-1) if i == -1 else (x,y))
assert any((x,y) == (75,1215) for _,x,y in two)
with (HERE / 'matched-two.txt').open('w',encoding='utf8') as out:
    for B,x,y in sorted(two):
        print(B,x,y,file=out)
result = dict(twins=sum(smoothness.values()),max_start=last,matched_pairs=len(two),
              matched_threes=three, thresholds={B:dict(twins=sum(n for p,n in smoothness.items() if p<=B),
                matched_pairs=sum(p<=B for p,x,y in two)) for B in (41,97,199)})
(HERE / 'twin-results.json').write_text(json.dumps(result,indent=2),encoding='utf8')
print(result)
