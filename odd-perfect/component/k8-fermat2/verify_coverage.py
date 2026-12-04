"""Verify stage boundaries, terminal input streams, checksums and completion records."""
from pathlib import Path
from collections import defaultdict, Counter
from hashlib import sha256
from math import isqrt
import json,re,sys

D=Path(__file__).resolve().parent
F=2**32
A=F-1
G=A*F
UM=1048576
VM=4194304
def obj(path):return json.loads((D/path).read_text(encoding='utf8'))
def contents(path):return (D/path).read_text(encoding='utf-8-sig')
def box(r):return (r['u_lo'],r['u_hi'],r['v_lo'],r['v_hi'])
def compact(intervals):
    out=[]
    for a,b in sorted(intervals):
        assert 1<=a<=b
        if out and a<=out[-1][1]+1:out[-1]=(out[-1][0],max(out[-1][1],b))
        else:out.append((a,b))
    return out
def variable(name,var):
    m=re.search(r'(?:(?<=;)|^)'+var+r'=(\[.*?\]);',contents(name),re.M)
    return json.loads(m.group(1))
def grouped_strips(path,bases):
    groups=defaultdict(list)
    for r in obj(path):
        a,b,c,d=box(r);i=r['box_id'];w,x,y,z=bases[i]
        assert w<=a<=b<=x and y<=c<=d<=z
        groups[i].extend([(a,(c,d),1),(b+1,(c,d),-1)])
    out={}
    for i,events in groups.items():
        ev=defaultdict(list)
        for a,iv,s in events:ev[a].append((iv,s))
        current=Counter();previous=None;strips={}
        for a,delta in sorted(ev.items()):
            for iv,s in delta:current[iv]+=s
            assert all(0<=n<=1 for n in current.values())
            vals=sorted(iv for iv,n in current.items() if n)
            assert all(x[1]<y[0] for x,y in zip(vals,vals[1:]))
            bounds=compact(vals)
            if bounds!=previous:strips[a]=bounds
            previous=bounds
        out[i]=strips
    return out
def stream(path,rows,ids):
    with (D/path).open() as f:
        seg=0;byid=defaultdict(list)
        while line:=f.readline():
            a,b,n=map(int,line.split());assert 1<=a<=b and n>0;seg+=1
            for _ in range(n):
                i,c,d=map(int,f.readline().split());ra,rb,rc,rd=rows[i]
                assert ra<=a<=b<=rb and (rc,rd)==(c,d)
                byid[i].append((a,b))
    assert set(byid)==set(ids)
    for i,v in byid.items():
        assert compact(v)==[(rows[i][0],rows[i][1])]
        assert sum(b-a+1 for a,b in v)==rows[i][1]-rows[i][0]+1
    return seg
def main():
    src=obj('initial-boxes.json');assert len(src)==3389
    old1='../k8-independent/fermat-first10000';old2='../k8-independent/fermat-gap2'
    assert ' support 0 ' in contents(old1+'.log') and contents(old2+'.log').strip().endswith('support 0')
    bn='exact-1048576-4194304';cn='cross-v-1048576-4194304'
    for s in [bn,cn]:assert contents(s+'.log').strip().endswith('COMPLETE 0')
    us=compact((max(a,10001),min(b,UM)) for a,b,c,d in src if b>=10001 and a<=UM)
    vs=compact((max(c,100002),min(d,VM)) for a,b,c,d in src if b>UM and d>=100002 and c<=VM)
    assert us==compact((max(a,10001),b) for a,b in variable(bn+'.gp','us'))
    assert vs==compact((max(c,100002),d) for s in [bn,cn] for c,d in variable(s+'.gp','vs'))
    base=obj('residual-boxes-1048576-4194304.json')
    assert [(r['box_id'],box(r)) for r in base]==[(i,tuple(v)) for i,v in enumerate(src) if v[1]>UM and v[3]>VM]
    bounds={r['box_id']:(max(UM+1,a),b,max(VM+1,c),d) for r in base for a,b,c,d in [box(r)]}
    assert grouped_strips('sharp-cells-5.json',bounds)==grouped_strips('sharp-merged-5.json',bounds)
    rows=list(map(box,obj('sharp-merged-5.json'))); assert len(rows)==7290
    plan=obj('terminal-plan.json');names=['short-384','short-384-16384','short-16384-262144','trace-10000','divisors']
    groups=[obj(n+'-rows.json') for n in names[:3]]+[plan['trace_indices'],plan['hard_indices']]
    assert sorted(i for ids in groups for i in ids)==list(range(len(rows)))
    direct={};bits={}
    for n,indices in zip(names[:-1],groups[:-1]):
        seg=stream(n+'.txt',rows,indices)
        ln=n if n in ('short-384','trace-10000') else n.replace('short','wheel',1)
        m=re.fullmatch(r'DONE segments=(\d+) prime_u=(\d+) prime_rows=(\d+) y_checked=(\d+) integral=(\d+)\s*',contents(ln+'.log'))
        assert m and int(m[1])==seg and int(m[5])==0
        direct[n]=dict(zip(['segments','prime_u','prime_rows','candidates','integral'],map(int,m.groups())))
        pick=[rows[i] for i in indices];max_d=max(d for a,b,c,d in pick);max_p=max(F+b for a,b,c,d in pick)
        assert isqrt(max_p)<=100000 and max_d<2**64
        if n.startswith('short'):
            num=max(A*(F+b)*(F+(G+d)//a) for a,b,c,d in pick)
            assert num<2**128 and max((G+d)//a for a,b,c,d in pick)+30030+F<2**64
            bits[n]=dict(max_p=max_p,v_bits=max_d.bit_length(),numerator_bits=num.bit_length())
        else:
            t=max((2*F*(F+b-1)+c+(G*(F+b)*(F+b-1)-3*b)//c)//a for a,b,c,d in pick)
            assert t<2**43 and F*(max_p-1)*t<2**128 and 4*F*(max_p-1)*t//min(a for a,b,c,d in pick)<2**128
            bits[n]=dict(max_p=max_p,v_bits=max_d.bit_length(),trace_bits=t.bit_length())
    proj=compact((rows[i][0],rows[i][1]) for i in groups[-1])
    assert [list(x) for x in proj]==plan['u_intervals']
    chunks=plan['chunks'];assert len(chunks)==25
    flat=[(a,b) for part in chunks for a,b in part]
    assert compact(flat)==proj and sum(b-a+1 for a,b in flat)==sum(b-a+1 for a,b in proj)==26731638
    for i,part in enumerate(chunks):assert variable(f'factor-chunks/{i:02}.gp','rows')==part
    reference_input=[tuple(map(int,r.split())) for r in contents('factor-chunks/all.txt').splitlines()]
    assert reference_input==[(i,a,b) for i,part in enumerate(chunks) for a,b in part]
    report=dict(prefix=[3,5,17,257,65537],defect=3,original_open_boxes=len(src),after_axes=len(base),after_corner_levels=len(rows),groups=dict(zip(names,map(len,groups))),direct_checks=direct,arithmetic_bounds=bits,hard_projection=26731638)
    if '--partial' in sys.argv:print(json.dumps(report,indent=2));return
    rec=obj('factor-completion.json')['records']; assert len(rec)==25
    refs=[tuple(map(int,r.split())) for r in contents('factor-chunks/primecounts.log').splitlines()]
    assert len(refs)==25
    for i,(idx,p,f,v,h,s) in enumerate(rec):
        assert i==idx and refs[i]==(i,p,f) and h==s==0
        assert contents(f'factor-chunks/{i:02}.log').strip()==f'COMPLETE {i} {p} {f} {v} {h} {s}'
    report['terminal_totals']=dict(zip(['prime_p','factorizations','u_divisibility_hits','integral','solutions'],(sum(v) for v in zip(*[r[1:] for r in rec]))))
    paths=['../k8-independent/fermat_boxes.py','../k8-independent/fermat-box-16.json','README.md','boxes.py','initial-boxes.json','residual-boxes-1048576-4194304.json','tighten.py','sharp-summary-5.json','sharp-cells-5.json','merge_cells.py','sharp-merged-5.json','audit-corners.py','verify_precut.py','precut-replay.json','short.cpp','wheel.cpp','trace.cpp','refcount.cpp','make_short.py','terminal_plan.py','terminal-plan.json','reconcile_logs.py','run_chunks.py','verify_coverage.py','factor-completion.json','factor-chunks/all.txt','factor-chunks/primecounts.log']
    for p in [old1,old2,bn,cn]+[f'factor-chunks/{i:02}' for i in range(25)]:paths.extend([p+'.gp',p+'.log'])
    for n in names[:-1]:
        ln=n if n in ('short-384','trace-10000') else n.replace('short','wheel',1)
        paths.extend([n+'.txt',ln+'.log'])
    paths.extend(n+'-rows.json' for n in names[:3])
    report['sha256']={n:sha256((D/n).read_bytes()).hexdigest() for n in paths}
    (D/'branch-certificate.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    print('Fermat residual coverage checked',report['terminal_totals'])
if __name__=='__main__':main()



