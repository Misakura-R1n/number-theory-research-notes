from collections import Counter
from pathlib import Path
from datetime import datetime
import json
from scan import ROOT, run
CHUNK=100_000_000_000
# Each data record contains the precise start. The same n can occur in different families.
# The first parameter ranges below have not been used by earlier scans.
groups = [(17,1,24,15), (19,1,24,20), (23,1,24,20), (29,1,24,20),
          (19,7,16,5), (23,7,16,10), (29,7,16,5)]
for p,b,last,blocks in groups:
    for i in range(blocks):
        label=f'far-p{p}-b{b}-k{last}-{i:02}'
        target=ROOT/(label+'-results.json')
        if target.exists(): continue
        run(label,p,b,250_000_000_000+i*CHUNK,CHUNK,last,True)
rows=[json.loads(f.read_text()) for f in sorted(ROOT.glob('far-*-results.json'))]
hist=Counter(h.get('first_failing_shift',501)-1 for row in rows for h in row['hits'])
summary=dict(blocks=len(rows),parameter_instances=sum(r['count'] for r in rows),
             hits=sum(len(r['hits']) for r in rows),exact_prefix_among_prime_tuple_hits=dict(sorted(hist.items())))
print('Final:',summary,flush=True)
(ROOT/'far-summary.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
