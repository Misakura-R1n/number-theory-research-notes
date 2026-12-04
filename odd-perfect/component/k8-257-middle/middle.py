"""Close potential geometry boxes by elementary interval arithmetic and exact integer search."""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor,as_completed
from contextlib import redirect_stdout
from functools import lru_cache
from importlib import util
import io,json,math,os,subprocess,time
from pathlib import Path
GDIR=Path(__file__).resolve().parent
os.chdir(GDIR)
def modu(n,f):
    s=util.spec_from_file_location(n,GDIR/f);m=util.module_from_spec(s);s.loader.exec_module(m);return m
G=modu('geometry','257-geometry.py')
SH=modu('sharp','refine-geometry.py')
BASES=['257-50000000.txt','257-12000000.txt','257-3000000.txt']
def up(a,b):return -(-a//b)
def load_prefixes():
    rows=[tuple(map(int,line.split())) for f in BASES for line in Path(f).read_text().splitlines()];vals=[p for z,p,lo,hi in rows]
    assert len(set(vals))==len(vals)==607 and min(vals)==65713 and max(vals)==75407 and vals==sorted(vals)
    for _,p,lo,hi in rows:
        R=65535*p;F=65536*(p-1);s=F-R
        assert lo==max(p+1,F//s+1) and hi==(3*F-1)//s
    return rows
def get_sections(fifth,geo,depth):
    pfx=(3,5,17,257,fifth);R=math.prod(pfx);F=2*math.prod(p-1 for p in pfx);g=F-R
    counts=Counter();events=defaultdict(list)
    @lru_cache(maxsize=8192)
    def powers(L):
        return tuple(G.first_power(p,L) for p in pfx)
    def can(zlo,zhi,spans):
        fixed=powers(zlo)
        w=[min(G.UNIT,up(zhi*G.UNIT,t)) for t in fixed]
        wt=[G.weight(l,h,zlo,zhi) for l,h in spans];hi=[b for _,b in spans]
        if not G.plausible(pfx,hi,w+wt):return False
        cuts={zhi}
        for p,t in zip(pfx,fixed):
            while t<zhi:
                cuts.add(t);t*=p
        low=zlo
        for z in sorted(cuts):
            fs=[min(G.UNIT,up(z*G.UNIT,t)) for t in powers(low)]
            ts=[G.weight(l,h,low,z) for l,h in spans]
            if G.plausible(pfx,hi,fs+ts):return True
            low=z+1
        return False
    def split(a,b,c,d,level):
        pl=max(fifth+1,up(F+a,g));pl+=pl%2==0
        ph=(F+b)//g;ph-=ph%2==0
        c+=c%2==0;d-=d%2==0
        if pl>ph or c>d:return
        ul=g*pl-F;uh=g*ph-F
        ql=max(pl+2,up(F*(ph-1)+c,uh));qh=(F*(pl-1)+d)//ul
        if ql>qh:return
        rl=max(ql+2,1+up(R*pl*ql-3,d));rh=1+(R*ph*qh-3)//c
        if rl>rh:return
        if not can(2*R*pl*ql*rl,2*R*ph*qh*rh,[(pl,ph),(ql,qh),(rl,rh)]):
            counts['weight']+=1;return
        if level==depth:
            counts['keep']+=1
            u=(c,d);events[a].append((u,1));events[b+1].append((u,-1));return
        for aa,bb in SH.halves(a,b):
            for cc,dd in SH.halves(c,d):split(aa,bb,cc,dd,level+1)
    for a,b,parts in geo['sections']:
        for c,d in parts:split(a,b,c,d,0)
    active=Counter();sections=[];prev=None
    for x,v in sorted(events.items()):
        if prev is not None and x>prev and active:
            vv=SH.merge(active)
            if sections and sections[-1][1]+1==prev and sections[-1][2]==vv:sections[-1][1]=x-1
            else:sections.append([prev,x-1,vv])
        for part,sgn in v:
            active[part]+=sgn
            if not active[part]:del active[part]
        prev=x
    return sections,counts
def run(args):
    p,scale,depth,cap=args
    pref=f'q{p}';checkpoint=Path(pref+'.json')
    if checkpoint.exists():return json.loads(checkpoint.read_text())
    start=time.monotonic()
    init=Path(f'geo-{p}-{scale}.json')
    if not init.exists():
        with redirect_stdout(io.StringIO()):G.run(p,scale)
    geo=json.loads(init.read_text())
    ss,counts=get_sections(p,geo,depth)
    inf=Path(pref+'-sections.txt')
    with inf.open('w') as fd:
        print(257,p,len(ss),file=fd)
        for a,b,sp in ss: print(a,b,len(sp),*(v for it in sp for v in it),file=fd)
    out=subprocess.run([str(GDIR/'geo-tail.exe'),str(inf),str(cap),pref],capture_output=True,text=True,check=True)
    stats={k:int(v) for word in out.stdout.split() for k,v in [word.split('=')]}
    assert stats['deferred']==sum(1 for _ in open(pref+'-deferred.txt'))
    assert stats['hits']==sum(1 for _ in open(pref+'-hits.txt'))
    rec=dict(p5=p,scale=scale,depth=depth,cap=cap,initial=geo['counts'],refined=counts,sections=len(ss),stats=stats,seconds=round(time.monotonic()-start,3))
    tmp=checkpoint.with_suffix('.tmp');tmp.write_text(json.dumps(rec,separators=(',',':')));tmp.replace(checkpoint)
    return rec
if __name__=='__main__':
    # Keep completed fifth-prime records atomic for resumable disjoint batches.
    ap=ArgumentParser();ap.add_argument('--scale',type=int,default=8);ap.add_argument('--depth',type=int,default=3);ap.add_argument('--cap',type=int,default=5000);ap.add_argument('--jobs',type=int,default=4);ap.add_argument('--indices',type=int,nargs='*');ap.add_argument('--range',type=int,nargs=2,default=(0,607));a=ap.parse_args()
    rows=load_prefixes();ix=a.indices if a.indices is not None else range(*a.range)
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        todo={pool.submit(run,(rows[i][1],a.scale,a.depth,a.cap)):i for i in ix}
        for f in as_completed(todo):
            r=f.result();print(r['p5'],r['sections'],r['stats']['deferred'],r['stats']['hits'],r['seconds'],flush=True)

