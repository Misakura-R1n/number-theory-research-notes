import json,sys
from pathlib import Path
from collections import defaultdict
here=Path(__file__).resolve().parent
T=int(sys.argv[1]);lo=int(sys.argv[2]) if len(sys.argv)>2 else -1;P=json.loads((here/'sharp-merged-5.json').read_text())
good=[i for i,r in enumerate(P) if lo*r['u_lo'] < r['v_hi']-r['v_lo']+1<=T*r['u_lo']]
events=defaultdict(list)
for i in good:
 r=P[i];events[r['u_lo']].append((i,1));events[r['u_hi']+1].append((i,0))
active=set();last=0;f=(here/f'short-{lo}-{T}.txt').open('w',encoding='ascii')
for a,ev in sorted(events.items()):
 if last<a and active:
  print(last,a-1,len(active),file=f)
  for i in sorted(active):
   d=P[i];print(i,d['v_lo'],d['v_hi'],file=f)
 for i,flag in ev:
  if flag:active.add(i)
  else:active.remove(i)
 last=a
assert not active
f.close(); print('rows',len(good),flush=True)
(here/f'short-{lo}-{T}-rows.json').write_text(json.dumps(good))
