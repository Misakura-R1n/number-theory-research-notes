"""Check geometry, coverage of the chosen integer axes and output protocols."""
import json
import hashlib
import importlib.util
from collections import defaultdict,Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from geometry import S,F,A,G,T,K,root,initialize,split,bounds,unite,weight,corner

def geometry_checks():
    coarse,_=initialize()
    cells=coarse
    visits=0
    for level in range(6):
        cells=[row for row in cells if bounds(*row)=='open']
        visits+=len(cells)
        if level<5:
            cells=[(aa,bb,cc,dd) for a,b,c,d in cells for aa,bb in split(a,b) for cc,dd in split(c,d)]
    merged=json.loads((root/'boxes-5.json').read_text())
    changes=defaultdict(list)
    for side,boxes in enumerate((cells,merged)):
        for a,b,c,d in boxes:
            changes[a].append((side,1,(c,d)));changes[b+1].append((side,-1,(c,d)))
    active=[Counter(),Counter()]
    for a,es in sorted(changes.items()):
        for side,sgn,iv in es:
            active[side][iv]+=sgn
            if active[side][iv]==0:del active[side][iv]
        assert unite(active[0])==unite(active[1])
        for side in active:
            assert all(n==1 for n in side.values())
            assert sum(d-c+1 for c,d in side)==sum(d-c+1 for c,d in unite(side))
    samples=0
    for a,b,c,d in coarse:
        if b*b>G+c or d*d>T(a):continue
        ac,ad,bc,bd=[corner(u,v) for u,v in [(a,c),(a,d),(b,c),(b,d)]]
        limits=[weight(bd,ac,i) for i in range(6)]+[weight(ad,bc,6),weight(ac,bd,7)]
        for u,v in [(a,c),(a,d),(b,c),(b,d),((a+b)//2,(c+d)//2)]:
            p=F+u;q=F+Fraction(G+v,u);r=1+(A*p*q-1)/v
            z=6*A*p*q*r
            assert p<=q<=r and T(u)==v*((r-F)*u-G)
            for i,s in enumerate([*S,p,q,r]):
                power=s**3
                while power<z:power*=s
                assert z*K<=limits[i]*power
                samples+=1
    return merged,dict(ordered_corner_weight_samples=samples,terminal_cells=len(cells),merged_cells=len(merged))

def exact_routing(rows):
    result=json.loads((root/'route.json').read_text())
    segments=result['segments']
    for mode in ('wheel','trace'):
        records=[]
        with (root/(mode+'.txt')).open() as src:
            for h in src:
                a,b,k=map(int,h.split());ids=[]
                for j in range(k):
                    i,c,d=map(int,next(src).split())
                    assert [c,d]==rows[i][2:]
                    ids.append(i)
                    if mode=='wheel':
                        hi_y=(G+d)//a;maxp=F+b
                        assert hi_y+F<2**64 and A*maxp*(F+hi_y)<2**128
                        assert d+30030*b<2**64
                    else:
                        B=F*(F+b-1)
                        t=(2*B+c+T(b)//c)//a+1
                        assert t<2**51 and 4*B*t<2**128
                        assert 1<=a<=b<2*F and 2*F*(F+a)-F-(F+a)-1==isqrt(4*T(a))
                records.append([a,b,ids])
        expected=[[a,b,[i for m,i in es if m==mode]] for a,b,es in segments if any(m==mode for m,i in es)]
        assert records==expected
    cover=[[] for row in rows];factors=[]
    for a,b,es in segments:
        for m,i in es:
            assert rows[i][0]<=a<=b<=rows[i][1]
            assert m in ('wheel','trace','factor')
            cover[i].append((a,b))
        if any(m=='factor' for m,i in es):
            assert all(m=='factor' for m,i in es)
            factors.append((a,b))
    assert all(unite(v)==[tuple(r[:2])] and sum(b-a+1 for a,b in v)==r[1]-r[0]+1 for v,r in zip(cover,rows))
    assert list(map(list,unite(factors)))==result['factor_ranges']
    return len(segments)

def main():
    f=root.parent/'k8-17'/'257-geometry.py'; original=f.parent/'geo-65539-12.json'
    s=importlib.util.spec_from_file_location('previous',f);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
    m.__file__=str(root/'geometry-replay-output.py')
    m.run(65539,12)
    old=json.loads(original.read_text());new=json.loads((root/original.name).read_text())
    assert all(old[k]==new[k] for k in ['sections','counts','q5','scale','gap'])
    rows,summary=geometry_checks()
    summary['axis_segments']=exact_routing(rows)
    for mode,prefix in [('wheel','DONE'),('trace','DONE'),('factor','COMPLETE')]:
        log=(root/(mode+'.log')).read_text().strip().splitlines()
        assert log and log[-1].startswith(prefix) and not any(s.startswith(('HIT','SOLUTION')) for s in log)
        if mode in ('wheel','trace'):
            assert log[-1].endswith('integral=0')
        else:
            assert log[-1].endswith(' 0') and log[-1].split()[2]=='697'
        summary[mode]=log[-1]
    summary['files']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [
        original,f,root/'geometry.py',root/'plan.py',root/'wheel.cpp',root/'trace.cpp',
        *[root/fn for fn in ['wheel.txt','trace.txt','factor.gp','route.json','boxes-5.json','wheel.log','trace.log','factor.log']]]}
    (root/'audit.json').write_text(json.dumps(summary,indent=2)+'\n')
    print({k:v for k,v in summary.items() if k!='files'})
if __name__=='__main__':main()
