"""Validate complete GP records, cross-check independent prime counts and archive them."""
from pathlib import Path
import json,re,sys
root=Path(__file__).resolve().parent
dst=root/'factor-chunks'
ref={int(i):(int(p),int(f)) for i,p,f in (r.split() for r in (dst/'primecounts.log').read_text().splitlines())}
def clean(path):
    return path.read_bytes().replace(b'\0',b'').decode('utf8','replace').replace('\r\n','\n')
got={}
for idx in range(25):
    logs=[dst/f'{idx:02}.log',dst/f'{idx:02}.running']
    for path in logs:
        if not path.exists():continue
        text=clean(path)
        if re.search(r'\x1b\[0;31m|\*\*\*',text): raise ValueError((path,text[-500:]))
        ends=re.findall(r'^COMPLETE (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)$',text,re.MULTILINE)
        if not ends:continue
        assert len(ends)==1
        entry=tuple(map(int,ends[0])); assert entry[0]==idx and entry[1:3]==ref[idx], (path,entry,ref[idx])
        solutions=re.findall(r'^SOLUTION (\d+) (\d+) (\d+)$',text,re.MULTILINE)
        assert len(solutions)==entry[-1]
        if path.suffix=='.running':
            plain=''.join('SOLUTION '+' '.join(x)+'\n' for x in solutions)+'COMPLETE '+' '.join(map(str,entry))+'\n'
            logs[0].write_text(plain,encoding='ascii')
        got[idx]=entry;break
print(f'validated {len(got)}/25',dict(sum_p=sum(x[1] for x in got.values()),factored=sum(x[2] for x in got.values()),divisor_hits=sum(x[3] for x in got.values()),integral=sum(x[4] for x in got.values()),solutions=sum(x[5] for x in got.values())),flush=True)
left=sorted(set(range(25))-got.keys())
if left:print('outstanding',left)
else:(root/'factor-completion.json').write_text(json.dumps(dict(expected=25,records=list(got.values())),indent=2))

