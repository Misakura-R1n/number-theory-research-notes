"""Match every maximal 484-edge parent reached by the 405-deletion search to its 574 test."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


root = Path(__file__).resolve().parent
results = root / 'project17-terminations'
files = [root / 'maximal484/level-18-maximal484-high16.txt',
         root / 'closure405/all-new-parents-484.txt']
parents = [s for path in files for s in path.read_text().splitlines()]
assert len(set(parents)) == len(parents) == 10182
bits = {('%d %d %d' % t).encode(): 1 << i
        for i, t in enumerate(combinations(range(18), 3))}
counts = Counter()
nodes = 0
for s in parents:
    mask = int(s, 16)
    name = sha256(s.encode()).hexdigest()
    answer = json.loads((results / (name + '.json')).read_text())
    assert answer['mask'] == s and answer['target'] == 574
    data = (results / (name + '.txt')).read_bytes()
    assert sha256(data).hexdigest() == answer['input']
    lines = data.splitlines()
    assert lines[0] == b'484' and len(set(lines[1:485])) == 484
    assert sum(bits[t] for t in lines[1:485]) == mask
    counts[answer['answer']] += 1
    nodes += answer['nodes']
assert counts == {'UNSAT': 10182}
record = dict(target=574, parent_edges=484, answers=counts, nodes=nodes,
              inputs={path.name: sha256(path.read_bytes()).hexdigest() for path in files})
(results / 'audit-all-maximal484.json').write_text(json.dumps(record, indent=2))
print(record)
