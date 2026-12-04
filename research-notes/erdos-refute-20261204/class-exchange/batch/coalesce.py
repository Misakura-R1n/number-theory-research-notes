"""Test if several simultaneous conflicts can be folded onto smaller residue systems."""
from pathlib import Path
from math import gcd,lcm
from itertools import combinations
from functools import cache
import argparse,json
from probe import HERE,EX,ROOT,read,Universe
from digit_folds import hull,fill

def candidates():
    out=[]
    for path in [*ROOT.glob('checked-*.txt'),*ROOT.glob('even-closed-*.txt'),ROOT/'even-shortest-288.txt',ROOT/'witness-half-no2.txt',EX/'thin-001.txt',*EX.glob('mixed-*-half.txt'),*HERE.glob('nine*-half.txt'),HERE/'selfridge-half.txt',*HERE.glob('fold-seven-*.1.txt'),*HERE.glob('bundles-*-half.txt'),*HERE.glob('jobs/*-half.txt')]:
        if path.exists():out.append((path,read(path)))
    for file in (ROOT/'small-conflicts').glob('*-full-*.json'):
        doc=json.loads(file.read_text());f=file.parent/doc['seed'];xx=[tuple(map(int,r.split())) for r in f.read_text().splitlines()[1:]];xx+= [(m,r) for st in doc['stages'] for m,r in st['classes']];a=dict(xx);assert len(a)==len(xx)
        if doc.get('remaining')==0:
            path=HERE/(file.stem+'-half.txt');path.write_text(''.join(f'{d} {r}\n' for d,r in sorted(a.items())),encoding='ascii');out.append((path,a))
    return out

def scan():
    unique={}
    for f,a in candidates():unique.setdefault(frozenset(a),(f,a))
    pairs=[]
    for (f,a),(g,b) in combinations(unique.values(),2):
        c=a.keys()&b.keys();pairs.append((len(c),2 in c,len(a)+len(b),f,g,sorted(c)))
    for row in sorted(pairs)[:15]:print(row[:3],row[3].name,row[4].name,row[5]);
    return sorted(pairs)

def best(A,B,maxdrop,qs,forbid=(),limit=1000):
    overlap=A.keys()&B.keys();u=Universe(list(A.items()));count=0
    for n in range(1,min(maxdrop,len(overlap))+1):
        for ds in combinations(sorted(overlap,reverse=True),n):
            kept={m:r for m,r in A.items() if m not in ds};active=[v if d in kept else -v for d,v in u.controls.items()]
            base=hull(u,active,1,0);H,R=base if base is not None else (1,0)
            for q in qs:
                if u.L%(q*H):continue
                pieces=[] if base is None else ([base] if q==1 else [w for i in range(q) if (w:=hull(u,active,q*H,R+H*i)) is not None])
                clear=kept|{m:-1 for m in forbid if m not in kept};added=fill(pieces,clear,B,n-1);count+=1
                if added is not None:
                    ans=kept|added;v=Universe(list(ans.items()));v.close();u.close();return ans,dict(drop=ds,pieces=pieces,q=q,H=H,added=sorted(added.items()),overlap=sorted(ans.keys()&B.keys()),tested=count)
                if count>=limit:break
            if count>=limit:break
        if count>=limit:break
    u.close();return None,dict(tested=count)

def main():
    p=argparse.ArgumentParser();p.add_argument('tag',nargs='?');p.add_argument('left',type=Path,nargs='?');p.add_argument('right',type=Path,nargs='?');p.add_argument('--scan',action='store_true');p.add_argument('--j',type=int,default=3);p.add_argument('--q',nargs='+',type=int,default=[1,2,3,4,5,6,8,9,12]);p.add_argument('--budget',type=int,default=700);p.add_argument('--unique4',action='store_true');a=p.parse_args()
    if a.scan:scan();return
    covers=[read(a.left),read(a.right)];history=[]
    for t in range(10):
        better=False
        for i in range(2):
            x,res=best(covers[i],covers[1-i],a.j,a.q,([2] if a.unique4 and 2 not in covers[i] else []),a.budget);res['side']=i;history.append(res);print(t,res,flush=True)
            if x is not None:covers[i]=x;better=True
        if not better:break
    tag=HERE/f'collapse-{a.tag}';tag.with_suffix('.json').write_text(json.dumps(history),encoding='ascii')
    for i,x in enumerate(covers):tag.with_suffix(f'.{i}.txt').write_text(''.join(f'{m} {r}\n' for m,r in sorted(x.items())),encoding='ascii')

if __name__=='__main__':main()
