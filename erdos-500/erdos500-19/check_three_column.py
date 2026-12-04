"""Verify full color-word lists, search receipts, and independent small-order catalogues."""
from collections import Counter
import json
from pathlib import Path
import sys

from local_trades import base, predicted
from three_column import patterns, template, encode_pattern
from trade_components import Catalogue


def validate_order(n):
    folder=base/'local-trades';cat=Catalogue(n)
    table=template(n)
    words=sorted({encode_pattern(b,table) for b in patterns(n)})
    archive=[int(s,16) for s in (folder/f'frohmader-{n}.txt').read_text().split()]
    assert words==archive
    keys={cat.canon(m) for m in words}
    assert len(keys)==len(words) and all(m.bit_count()==predicted(n) for m in words)
    if n in (13,14,16):
        f=base.parent/'erdos500-17'/f'level-{n}.txt'
        oracle={int(line,16) for line in f.read_text().split()}
        best={m for m in oracle if m.bit_count()==predicted(n)}
        assert keys<=best
        return dict(n=n,models=len(keys),full_extremal_classes=len(best))
    budget=4
    log=folder/f'frohmader-{n}-d{budget}.jsonl'
    results=[json.loads(line) for line in log.read_text().splitlines()]
    assert len(results)==len(words) and {int(r['parent'],16) for r in results}==set(words)
    assert all(r['budget']==budget and r['n']==n and r['edges']==predicted(n) and
               r['witness'] is None and r['nodes']>0 for r in results)
    return dict(n=n,models=len(keys),edges=predicted(n),budget=budget,
                nodes=sum(r['nodes'] for r in results),most_candidates=max(r['candidates'] for r in results))


if __name__=='__main__':
    folder=base/'local-trades'
    orders=[validate_order(n) for n in map(int,sys.argv[1:])]
    for row in orders:
        (folder/f'certified-three-column-{row["n"]}.json').write_text(json.dumps(row),encoding='utf8')
        print(row,flush=True)

