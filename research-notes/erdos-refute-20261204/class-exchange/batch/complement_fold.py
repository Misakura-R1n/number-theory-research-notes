"""Rebuild one half around the small disjoint tail exposed by the CRT folds."""
import os,subprocess,argparse,json,sys
from pathlib import Path
from probe import read,HERE,ROOT,Universe
sys.path.insert(0,str(ROOT))
from adaptive_lift273 import solve
from check_lift273 import check

def run(tag,other,seed,keep,periods,steps,limit,rng):
    ban=set(read(other))-set(keep);a=read(seed)
    initial=HERE/f'complement-{tag}-init.txt';initial.write_text('0 2 0\n'+''.join(f'{d} {r}\n' for d,r in a.items()),encoding='ascii');env={**os.environ,'COVER273_SEED':str(initial)}
    cases=[]
    for L in periods:
        f=HERE/f'complement-{tag}-{L}.txt';p=subprocess.run([str(ROOT/'cover_walk_fast.exe'),str(L),'2',str(steps),str(rng),str(f),*map(str,sorted(ban))],env=env,capture_output=True,text=True,check=True);print(p.stdout.strip(),flush=True)
        holes=int(f.read_text().splitlines()[0].split()[2]);cases.append((holes/L,holes,f))
    for _,holes,f in sorted(cases)[:2]:
        if holes:
            solve(f,ban,9,3,limit,rng)
            out=f.with_name(f.stem+f'-full-{rng}.json')
            if not out.exists():continue
            full,xx=check(out,False,ban);assert not xx
        else:full=dict(tuple(map(int,r.split())) for r in f.read_text().splitlines()[1:])
        u=Universe(list(full.items()));u.close();(HERE/f'complement-{tag}-half.txt').write_text(''.join(f'{d} {r}\n' for d,r in sorted(full.items())),encoding='ascii');print('CLOSED',tag,len(full),sorted(full.keys()&read(other).keys()),flush=True);return

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('other',type=Path);p.add_argument('seed',type=Path);p.add_argument('--keep',nargs='+',type=int,default=[2,6]);p.add_argument('--periods',nargs='+',type=int,default=[5040,15120,27720]);p.add_argument('--steps',type=int,default=800);p.add_argument('--limit',type=int,default=45000);p.add_argument('--rng',type=int,default=9713);a=p.parse_args();run(a.tag,a.other,a.seed,a.keep,a.periods,a.steps,a.limit,a.rng)
