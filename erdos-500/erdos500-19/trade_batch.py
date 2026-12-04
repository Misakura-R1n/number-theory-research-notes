"""Check all color words for 19 through 30 vertices and specified color words above 30."""
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from time import monotonic
import sys

from local_trades import base, controls, search, seed


def do(job):
    k,word,drop,budget=job
    colors='R'+format(word,f'0{k-2}b').replace('0','R').replace('1','B')+'R'
    start=monotonic()
    n,H=seed(colors,drop)
    ans=search(n,H,budget)
    return dict(job=job,colors=colors,seconds=round(monotonic()-start,3),**ans)


if __name__=='__main__':
    first,last,budget,workers=map(int,sys.argv[1:])
    folder=base/'local-trades'
    folder.mkdir(exist_ok=True)
    file=folder/f'all-words-{first}-{last}-b{budget}.jsonl'
    done=set()
    if file.exists():
        for line in file.read_text().splitlines():
            r=json.loads(line)
            assert not r['witness']
            done.add(tuple(r['job']))
    jobs=[(k,w,d,budget) for k in range(first,last+1) for w in range(1<<(k-2)) for d in (2,1,0)]
    assert len(set(jobs))==len(jobs)
    pending=[j for j in jobs if j not in done]
    with ProcessPoolExecutor(workers) as pool, file.open('a',encoding='utf8') as out:
        for i,r in enumerate(pool.map(do,pending,chunksize=2),len(done)+1):
            out.write(json.dumps(r)+'\n');out.flush()
            if r['witness']:raise RuntimeError(f'Validated complete witness at {r["job"]}')
            if i%100==0 or i==len(jobs):print(i,len(jobs),r['n'],flush=True)

