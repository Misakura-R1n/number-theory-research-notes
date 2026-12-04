from pathlib import Path
from math import prod,gcd
rows=Path('mixed-three-hard.txt').read_text().splitlines()
tasks=[]
for line in rows:
    l,*a=map(int,line.split())
    old=a[:l];p,lo,hi=a[l:];s=old+[p]
    M=prod(s);F=2*prod(x-1 for x in s)
    for d in range(1,(l+3+min(s)-2)//2+1,2):
        if d%gcd(M,F)==0:tasks.append((s,M,F,d))
with Path('mixed-three-hard.gp').open('w') as f:
    print('reset_counts();',file=f)
    for s,M,F,d in tasks:
        print(f'finish_pair({s},{M},{F},{d});',file=f)
    print('print("VERIFIED ",leaves," ",solutions," ",factors," ",trace_tests," ",direct_tests);',file=f)
    print('quit()',file=f)
print(len(rows),len(tasks))
