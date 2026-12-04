"""Exhaust bounded local-trade layers of maximal 484 parents, immediately testing new 19 extensions."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import subprocess,json,sys
import extend_new as ex
R=ex.HERE
def main(radius,cap):
    folder=R/f'parent484-bfs-{radius}';folder.mkdir(exist_ok=True)
    initial=json.loads((R/'walk484-pilot-terminals.json').read_text())['parents']
    out=folder/'all.jsonl'
    if not out.is_file():
        with out.open('w') as f:
            for raw,r in initial.items():f.write(json.dumps(dict(mask=raw,depth=0,origin='pilot',terminal=r['status']),separators=(',',':'))+'\n')
    knownset={s:i for i,s in enumerate(json.loads((ex.BASE/'two-extra-links/catalogue.json').read_text())['parents'])}
    while True:
        records=[json.loads(l) for l in out.read_text().splitlines()];known={int(r['mask'],16) for r in records}
        assert len(known)==len(records)
        done={int(p.stem.split('-')[1]) for p in folder.glob('done-*.json')}
        level=next((r['depth'] for r in records if r['depth'] not in done),None)
        if level is None or len(records)>=cap:break
        parents=[int(r['mask'],16) for r in records if r['depth']==level];src=folder/f'level-{level}.txt'
        src.write_text(''.join(format(h,'x')+'\n' for h in parents))
        counts=Counter()
        for k in range(1,radius+1):
            edits=folder/f'trades-{level}-{k}.txt'
            if not edits.is_file():
                tmp=edits.with_suffix('.tmp')
                res=subprocess.run([R/'maximal484_trades.exe',str(k),src,tmp,'0',str(len(parents))],capture_output=True,check=True,text=True);tmp.replace(edits)
            for row in edits.read_text().splitlines():
                s=list(map(int,row.split()));i=s[0];add=s[1:k+1];deleted=s[k+1:]
                h=(parents[i]&~sum(1<<j for j in deleted))|sum(1<<j for j in add)
                can=ex.project17.cat18.canon(h);counts[f'raw{k}']+=1
                if can in known:continue
                code=format(can,'x');known.add(can)
                E=ex.project17.cat18.as_set(can)
                assert len(E)==484 and all(any(t not in E for t in combinations(q,3)) for q in combinations(range(18),4))
                assert min(sum(v in t for t in E) for v in range(18))>=80
                assert all(e in E or any(all(tuple(sorted((*p,x))) in E for p in combinations(e,2)) for x in range(18) if x not in e) for e in combinations(range(18),3))
                if code in knownset:
                    ix=knownset[code];f=ex.BASE/'two-extra-links'/f'parent-{ix}-574.json';assert json.loads(f.read_text())['answer']=='UNSAT';term={'kind':'prior-two','id':ix}
                else:term=ex.terminal(can)
                q=dict(mask=code,depth=level+1,origin=format(parents[i],'x'),added=add,deleted=deleted,terminal=term)
                with out.open('a') as f:f.write(json.dumps(q,separators=(',',':'))+'\n')
                counts[term['kind']]+=1
                if term['kind']=='SAT':raise RuntimeError('genuine 19-counterexample verified on all foursets')
                if len(known)>=cap:print('bounded limit',len(known),dict(counts),flush=True);return
        (folder/f'done-{level}.json').write_text(json.dumps(dict(level=level,seeds=len(parents),counts=counts)))
        print('level',level,len(parents),dict(counts),'total',len(known),flush=True)
    print('finished',len(records),len(done),'complete component',level is None,flush=True)
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]))
