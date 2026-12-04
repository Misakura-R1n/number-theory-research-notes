from concurrent.futures import ProcessPoolExecutor,as_completed
from functools import lru_cache
from pathlib import Path
from itertools import combinations
from math import lcm,gcd
from hashlib import sha256
import sys,argparse,json
import numpy as np
from sympy import divisors,isprime
HERE=Path(__file__).resolve().parent;EX=HERE.parent;ROOT=EX.parent
sys.path.insert(0,str(EX))
from exchange import Universe
from mixed_sheets import eligible,fill

def read(path):
    rows=[tuple(map(int,s.split())) for s in Path(path).read_text().splitlines() if s]
    out=dict(rows);assert len(rows)==len(out) and all(m>1 and isprime(2*m+1) and 0<=r<m for m,r in rows)
    return out

def profiles(a,b):
    T=lcm(*b);common=sorted(a.keys()&b.keys());n=len(common);ids={d:i for i,d in enumerate(common)}
    assert n<=16
    hits=np.zeros(T,np.int32);locked=np.zeros(T,bool)
    for d,r in b.items():
        if d in ids:hits[r::d]|=1<<ids[d]
        else:locked[r::d]=True
    counts=np.bincount(hits[~locked],minlength=1<<n)
    assert not counts[0]
    for j in range(n):
        k=1<<j;rows=counts.reshape(-1,2*k)
        rows[:,k:]+=rows[:,:k]
    return [(len(common)-m.bit_count(),int(counts[m]),T,tuple(d for k,d in enumerate(common) if m>>k&1)) for m in range(1,1<<n)]

def optimize(X,available,rng,trials,rounds):
    if not len(X):return X,[]
    if not available:return X,[]
    chosen=None;best=None
    for tr in range(trials):
        order=available if not tr else sorted(available,key=lambda d:d*rng.uniform(.35,2.6))
        free,alloc=fill(X,order,rng)
        if best is None or len(free)<len(best):best=free;chosen=alloc
        if not len(best):break
    if len(best) and len(X)*len(available)<=1000000 and rounds:
        # Use sparse coordinates sorted into residue groups; counts track multiplicity.
        counts=np.zeros(X.size,np.int16)
        groups={}
        state=dict(chosen)
        for d in available:
            u,ix=np.unique(X%d,return_inverse=True)
            groups[d]=(u,ix)
            if d in state:counts+=ix==np.searchsorted(u,state[d])
        beststate=dict(state);bestcount=len(best)
        order=available.copy()
        for _ in range(rounds):
            rng.shuffle(order)
            for d in order:
                u,ix=groups[d]
                if d in state:counts-=ix==np.searchsorted(u,state[d])
                scores=np.bincount(ix[counts==0],minlength=len(u))
                val=int(rng.choice(np.flatnonzero(scores==scores.max())))
                state[d]=int(u[val]);counts+=ix==val
            n=np.count_nonzero(counts==0)
            if n<bestcount:bestcount=n;beststate=dict(state);best=X[counts==0]
            if not n:break
        chosen=list(beststate.items())
    return best,chosen

def verify_base_sets(left,right):
    for rows in (left,right):
        u=Universe(list(rows.items()));u.close()

def verify(rec):
    a=read(rec['left']);b=read(rec['right'])
    assert set(rec['drop'])<=a.keys()&b.keys()
    orig=len(a.keys()&b.keys());T=lcm(*b)
    for d in rec['drop']:del b[d]
    mask=np.ones(T,bool)
    for d,r in b.items():mask[r::d]=False
    E=np.flatnonzero(mask);assert len(E)==rec['holes']
    fixed=set(a)|set(b)|set(rec['drop']);new={}
    for q,ps in rec['steps']:
        assert q>=1
        lifted=np.concatenate([E+j*T for j in range(q)])
        T*=q
        for d,r in ps:
            assert d not in fixed and d not in new and d>1 and isprime(2*d+1) and 0<=r<d and T%d==0
            new[d]=r
            lifted=lifted[lifted%d!=r]
        E=lifted
    assert not len(E)
    b.update(new);verify_base_sets(a,b)
    residual=sorted(a.keys()&b.keys());assert len(residual)==orig-len(rec['drop'])
    return {'collisions':residual,'right_classes':len(b),'added':len(new),'period':T},b

def execute(job):
    lf,rf,drop,limit,width,trials,seed=job
    key=sha256(json.dumps([lf,rf,drop,limit,width,trials,seed]).encode()).hexdigest()[:16]
    out=HERE/'jobs'/f'{key}.json'
    if out.exists():return json.loads(out.read_text())
    a=read(lf);b=read(rf);T=lcm(*b)
    for d in drop:del b[d]
    E=np.ones(T,bool)
    for d,r in b.items():E[r::d]=False
    X=np.flatnonzero(E);holes=len(X)
    banned=set(a)|set(b)|set(drop);rng=np.random.default_rng(seed)
    initial=(T,X,[],frozenset())
    beam=[initial];minimum=(T/len(X) if len(X) else 1e99)
    rec=dict(left=lf,right=rf,drop=drop,holes=holes,initial=T,closed=False,key=key)
    done=False
    for depth in range(9):
        choices={}
        for L,U,stages,used in beam:
            axes=[1] if depth==0 else [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
            for q in axes:
                P=L*q
                if P>=2**61 or len(U)*q>limit:continue
                if sum(t==q for t,_ in stages)>=(1 if q>13 else 3):continue
                fresh=[d for d in eligible(P) if d not in banned and d not in used]
                if not fresh and depth!=0:continue
                Y=(U[:,None]+L*np.arange(q)).ravel()
                remain,items=optimize(Y,fresh,rng,trials,2 if depth<=3 else 0)
                new=(P,remain,stages+[(q,items)],used|{d for d,r in items})
                if not len(remain):
                    rec.update(steps=new[2],closed=True)
                    checked,b_out=verify(rec);rec.update(checked)
                    (HERE/'jobs'/f'{key}-half.txt').write_text(''.join(f'{d} {r}\n' for d,r in sorted(b_out.items())),encoding='ascii')
                    done=True;break
                minimum=max(minimum,P/len(remain))
                if P not in choices or len(remain)<len(choices[P][1]):choices[P]=new
            if done:break
        if done or not choices:break
        by_size=sorted(choices.values(),key=lambda z:len(z[1]))
        by_mass=sorted(choices.values(),key=lambda z:len(z[1])/z[0])
        beam=by_size[:width]+[z for z in by_mass if not any(x[0]==z[0] for x in by_size[:width])][:width]
    if not done:rec.update(best_inverse_density=minimum)
    f=out.with_suffix('.tmp');f.write_text(json.dumps(rec,separators=(',',':')),encoding='utf8');f.replace(out)
    return rec

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--parallel',type=int,default=3)
    ap.add_argument('--targets',nargs='+',type=int,default=[6,5,4,3])
    ap.add_argument('--cases',type=int,default=3);ap.add_argument('--limit',type=int,default=20000)
    ap.add_argument('--width',type=int,default=1);ap.add_argument('--trials',type=int,default=1)
    ap.add_argument('--seed',type=int,default=27351);ap.add_argument('--extra',nargs='*',default=[])
    ap.add_argument('--left',default=str(HERE/'selfridge-half.txt'));ap.add_argument('--right',nargs='*')
    args=ap.parse_args()
    (HERE/'jobs').mkdir(exist_ok=True)
    left=Path(args.left);a=read(left)
    files=[Path(s) for s in args.right] if args.right else sorted(ROOT.glob('checked-*.txt'))+[left]
    options=[]
    for f in files:
        b=read(f);T=lcm(*b)
        if T>2000000:continue
        for end,n,T,drop in profiles(a,b):options.append((end,n,T,str(f),drop))
    jobs=[];printed=[]
    for k in args.targets:
        cand=sorted((z for z in options if z[0]==k),key=lambda z:(z[1]/z[2],z[1],len(z[4])))
        chosen=[];seen=set()
        for z in cand:
            sig=(z[1],z[2],z[4])
            if sig in seen:continue
            seen.add(sig);chosen.append(z)
            if len(chosen)>=args.cases:break
        printed.append((k,[(z[1],z[2],Path(z[3]).name,z[4]) for z in chosen]))
        jobs.extend((str(left),rf,drop,args.limit,args.width,args.trials,args.seed) for end,n,T,rf,drop in chosen)
    print('batch',printed,flush=True)
    with ProcessPoolExecutor(args.parallel) as pool:
        fut={pool.submit(execute,j):j for j in jobs}
        for x in as_completed(fut):
            rec=x.result()
            print(rec['key'],Path(rec['right']).name,rec['drop'],rec['holes'],
                  rec.get('collisions',rec.get('best_inverse_density')),flush=True)
if __name__=='__main__':main()
