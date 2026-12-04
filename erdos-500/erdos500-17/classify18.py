"""Enumerate all extremal 18-vertex configurations by minimum-degree deletion."""
from collections import Counter
from pathlib import Path
import json
import shutil
import sys

import extend19 as search
import out_of_core19 as driver


broad = search.HERE.parent / 'erdos500-19'
search.OUT = search.HERE.parent / 'erdos500-18'
search.TARGETS = {18: 486}
for n in range(18, 3, -1):
    search.TARGETS[n - 1] = (search.TARGETS[n] * (n - 3) + n - 1) // n


def seed():
    search.OUT.mkdir(exist_ok=True)
    binary = 'row_orbits19.dll'
    local = search.OUT / binary
    if not local.exists():
        shutil.copyfile(broad / binary, local)
    assert driver.hashfile(local) == driver.hashfile(broad / binary)
    source = broad / 'level-10.txt'
    reference = json.loads((broad / 'level-10.json').read_text())
    assert driver.hashfile(source) == reference['sha256']
    threshold = search.TARGETS[10]
    assert threshold == 73
    hist = Counter()
    out = search.inpath(10)
    tmp = out.with_suffix('.seed')
    previous = -1
    with source.open('rb') as rows, tmp.open('wb') as keep:
        for line in rows:
            mask = int(line, 16)
            assert mask > previous
            previous = mask
            edges = mask.bit_count()
            if edges >= threshold:
                hist[edges] += 1
                keep.write(line)
    assert hist == {int(k): v for k, v in reference['counts'].items() if int(k) >= threshold}
    digest = driver.hashfile(tmp)
    if out.exists():
        assert digest == driver.hashfile(out)
        tmp.unlink()
    else:
        tmp.replace(out)
    record = dict(n=10, threshold=threshold, classes=sum(hist.values()),
                  counts=hist, sha256=digest, input=reference['sha256'])
    out.with_suffix('.json').write_text(json.dumps(record, indent=2), encoding='utf8')
    print(record, flush=True)


if __name__ == '__main__':
    first, last, workers, width = map(int, sys.argv[1:])
    assert 11 <= first <= last <= 18 and workers > 0 and width > 0
    seed()
    for n in range(first, last + 1):
        record = search.inpath(n).with_suffix('.json')
        if record.is_file():
            old = json.loads(record.read_text())
            assert old['threshold'] == search.TARGETS[n]
            assert old['input'] == driver.hashfile(search.inpath(n - 1))
            assert old['sha256'] == driver.hashfile(search.inpath(n))
            continue
        driver.stage(n, workers, width)

