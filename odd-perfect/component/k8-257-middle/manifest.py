from pathlib import Path
import hashlib,json
base=Path.cwd()
names={'README.md','257-geometry.py','refine-geometry.py','middle.py','bands.py','geo-tail.cpp','factor.py','factor.gp','pratt.py','audit.py','replay.py','audit.json','replay.json','pratt.jsonl.gz','composites.json','integer-hits.json'}
for pat in ['257-*.txt','geo-*.json','q*.json','q*-sections.txt','q*-deferred.txt','q*-hits.txt','band*-deferred.txt','band*.json','band*-factors.jsonl.gz']:
    names.update(p.name for p in base.glob(pat))
h={n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in sorted(names)}
(base/'MANIFEST.json').write_text(json.dumps(h,indent=2)+'\n')
assert all(hashlib.sha256((base/n).read_bytes()).hexdigest()==v for n,v in h.items())
print(len(h),'file hashes')
