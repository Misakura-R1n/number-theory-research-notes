"""Use the unconditional x²−1 classification to check the two outer positions."""
from collections import defaultdict
from itertools import combinations
import json
from test_twins import HERE, groups as adjacent_groups, signature, same_support


def load_centers(filename, parity):
    data = list(map(int,(HERE / filename).read_text(encoding='ascii').split()))
    assert all(c>=2 and c%2 == parity for c in data)
    assert all(a>b for a,b in zip(data,data[1:]))
    return data


odds = [2*x+1 for (a,b),vals in adjacent_groups.items()
        if (a|b).bit_length() <= 25 for x in vals]
evens = load_centers('evensort.tmp',0)
assert (len(odds),len(evens)) == (13374,2849)
assert len(set(odds+evens)) == 16223
groups = defaultdict(list)
for center in odds+evens:
    sig = signature(center-1),signature(center+1)
    assert (sig[0]|sig[1]).bit_length() <= 25
    groups[sig].append(center)

# Theorem 1(e) of Luca and Najman gives exactly 16,223 centers above 1.
two, three = [], []
for centers in groups.values():
    for x,y in combinations(sorted(centers),2):
        two.append((x,y))
        if same_support(x,y):
            three.append((x-1,y-1))
result = dict(centers=len(odds)+len(evens), outer_position_pairs=sorted(two),
              length_three_witnesses=three)
(HERE/'gap-two-results.json').write_text(json.dumps(result,indent=2),encoding='utf8')
print(result)
