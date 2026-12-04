"""Run disjoint indexed blocks and unite their canonical children."""
from concurrent.futures import ProcessPoolExecutor, as_completed
from collections import Counter
from pathlib import Path
import argparse
import json
import os
import time
import ladder


def run(n,workers,block):
    entries=Path(f"level-{n-1}.txt").read_text().split()
    length=len(entries)
    hits=set()
    models=0
    begin=time.monotonic()
    ranges=[(lo,min(length,lo+block)) for lo in range(0,length,block)]
    with ProcessPoolExecutor(workers) as executor:
        tasks={executor.submit(ladder.work,n,lo,hi):(lo,hi) for lo,hi in ranges}
        for job in as_completed(tasks):
            lo,hi=tasks[job]
            job.result()
            stem=f"slice-{n}-{lo}-{hi}" if (lo,hi)!=(0,length) else f"level-{n}"
            hits.update(int(s,16) for s in Path(stem+".txt").read_text().split())
            models+=json.loads(Path(stem+".json").read_text())["models"]
    Path(f"level-{n}.txt").write_text("".join(f"{x:x}\n" for x in sorted(hits)),encoding="ascii")
    record=dict(n=n,parents=length,outputs=len(hits),models=models,
                counts=dict(Counter(x.bit_count() for x in hits)),wall=round(time.monotonic()-begin,2))
    Path(f"level-{n}.json").write_text(json.dumps(record),encoding="utf8")
    print("COMPLETE",record,flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("lo",type=int)
    a.add_argument("hi",type=int)
    a.add_argument("--workers",type=int,default=5)
    a.add_argument("--block",type=int,default=25)
    x=a.parse_args()
    os.environ["LADDER_NATIVE"]="1"
    for n in range(x.lo,x.hi+1):
        run(n,x.workers,x.block)
