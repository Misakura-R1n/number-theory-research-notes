"""Run large catalogue stages with memory-mapped input and a disk-based union."""
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from contextlib import ExitStack
from functools import cache
from hashlib import file_digest
import heapq
import json
from math import comb
import mmap
from pathlib import Path
import sys
from time import monotonic

import extend19 as search


def hashfile(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def binpath(n):
    return search.OUT/f'level-{n}.bin'


def prepare(n):
    path=search.inpath(n)
    binary=binpath(n)
    digest=hashfile(path)
    record=binary.with_suffix('.bin.json')
    if record.is_file() and binary.is_file():
        old=json.loads(record.read_text())
        if old['input']==digest and binary.stat().st_size==old['bytes']:
            return digest
    width=(comb(n,3)+7)//8
    tmp=binary.with_suffix('.bin.tmp')
    count=0
    with path.open('rb') as src,tmp.open('wb') as dest:
        for line in src:
            dest.write(int(line,16).to_bytes(width,'big'))
            count+=1
    tmp.replace(binary)
    record.write_text(json.dumps(dict(input=digest,bytes=count*width)),encoding='utf8')
    return digest


class MaskView:
    def __init__(self,n):
        self.width=(comb(n,3)+7)//8
        self.source=binpath(n).open('rb')
        self.data=mmap.mmap(self.source.fileno(),0,access=mmap.ACCESS_READ)

    def __len__(self):
        return len(self.data)//self.width

    def __getitem__(self,interval):
        raw=self.data[interval.start*self.width:interval.stop*self.width]
        return [int.from_bytes(raw[i:i+self.width],'big') for i in range(0,len(raw),self.width)]


@cache
def read(n):
    return MaskView(n)


def work(job):
    search.read=read
    return search.slice_job(job)


def combine(sources,destination,count=False):
    total=0
    hist=Counter()
    temp=destination.with_suffix('.merging')
    with ExitStack() as bundle,temp.open('wb') as out:
        streams=[map(lambda s:int(s,16),bundle.enter_context(p.open('rb'))) for p in sources]
        last=None
        for val in heapq.merge(*streams):
            if last==val:continue
            out.write(f'{val:x}\n'.encode())
            last=val
            total+=1
            if count:hist[val.bit_count()]+=1
    temp.replace(destination)
    return total,hist


def stage(n,workers,width):
    digest=prepare(n-1)
    population=len(read(n-1))
    folder=search.OUT/f'order-{n}'
    folder.mkdir(exist_ok=True)
    sections=[(n,left,min(left+width,population),digest) for left in range(0,population,width)]
    start=monotonic()
    models=0
    processed=0
    iterator=iter(sections)
    with ProcessPoolExecutor(workers) as pool:
        pending={pool.submit(work,job) for job in (sections[:min(len(sections),2*workers)])}
        for _ in range(len(pending)):next(iterator)
        while pending:
            done,pending=wait(pending,return_when=FIRST_COMPLETED)
            for f in done:
                rec=f.result()
                models+=rec['models']
                processed+=1
                if processed%100==0:
                    print('shards',processed,len(sections),round(monotonic()-start),flush=True)
                job=next(iterator,None)
                if job is not None:pending.add(pool.submit(work,job))
    sources=[search.saves(n,lo,hi)[1] for _,lo,hi,_ in sections]
    roundnum=0
    while len(sources)>64:
        roundnum+=1
        mids=[]
        for i in range(0,len(sources),64):
            mid=folder/f'merge-{roundnum}-{i//64}.txt'
            combine(sources[i:i+64],mid)
            mids.append(mid)
        sources=mids
    total,hist=combine(sources,search.inpath(n),True)
    rec=dict(n=n,threshold=search.TARGETS[n],parents=population,models=models,classes=total,
             counts=dict(sorted(hist.items())),input=digest,sha256=hashfile(search.inpath(n)),
             seconds=round(monotonic()-start,2))
    (search.OUT/f'level-{n}.json').write_text(json.dumps(rec,indent=2),encoding='utf8')
    print(rec,flush=True)


if __name__=='__main__':
    stage(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
