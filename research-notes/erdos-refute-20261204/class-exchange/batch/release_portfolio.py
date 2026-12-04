"""Price tentative label transfers before rebuilding either side."""
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import subprocess,json,os,argparse
import numpy as np
from probe import read,HERE,ROOT

def run(L,src,seed,picks,steps,size):
    A=read(src);B=read(seed);T=lcm(*A);assert T<10**6
    cover=np.zeros(T,dtype=np.int32);fixed=np.zeros(T,dtype=bool)
    for d,r in A.items():
        if d in picks:cover[r::d]|=1<<picks.index(d)
        else:fixed[r::d]=True
    bins=np.bincount(cover[~fixed],minlength=1<<len(picks));assert not bins[0]
    for i in range(len(picks)):
        h=1<<i;x=bins.reshape(-1,2*h);x[:,h:]+=x[:,:h]
    init=HERE/f'optimistic-base-{L}.txt';init.write_text('0 2 0\n'+''.join(f'{d} {r}\n' for d,r in B.items()),encoding='ascii');env={**os.environ,'COVER273_SEED':str(init)};work=HERE/'optimistic';work.mkdir(exist_ok=True)
    out=[]
    for n in range(size+1):
        for ss in combinations(picks,n):
            bit=sum(1<<picks.index(m) for m in ss);bad=sorted(A.keys()-set(ss)-{2,6});f=work/f"rel-{L}-{'_'.join(map(str,ss)) or 'none'}.txt"
            if not f.exists():subprocess.run([str(ROOT/'cover_walk_fast.exe'),str(L),'2',str(steps),'87361',str(f),*map(str,bad)],env=env,stdout=subprocess.DEVNULL,check=True)
            _,_,holes=map(int,f.read_text().splitlines()[0].split());out.append((int(bins[bit]),holes,ss,f.name))
    front=[]
    for a,h,ss,f in sorted(out):
        if not front or h<front[-1][1]:front.append((a,h,ss,f))
    rec=dict(L=L,T=T,source=str(src),seed=str(seed),picks=picks,front=front,states=out);(HERE/f'optimistic-{L}.json').write_text(json.dumps(rec,separators=(',',':')),encoding='ascii');print('FRONT',front,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('L',type=int);p.add_argument('--source',type=Path,default=HERE/'bundles-a4kill8-half.txt');p.add_argument('--seed',type=Path,default=ROOT/'checked-half-no3-5040.txt');p.add_argument('--picks',nargs='+',type=int,default=[5,14,15,20,21,30,35,56,63]);p.add_argument('--steps',type=int,default=60);p.add_argument('--size',type=int,default=4);a=p.parse_args();run(a.L,a.source,a.seed,a.picks,a.steps,a.size)
