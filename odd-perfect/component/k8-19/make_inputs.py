from pathlib import Path
import re
root=Path(__file__).resolve().parent
src=root.parent/'k8-independent'/'fourth19-capped.log'
rows=[]
for line in src.read_text().splitlines():
    m=re.fullmatch(r'SKIP \[3, 5, 19, (\d+), (\d+)\] (\d+) (\d+)',line)
    if m:
        rows.append(tuple(map(int,m.groups())))
assert len(rows)==len(set(rows)) and len(rows)>1000
(root/'prefixes.txt').write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
print(len(rows))
