"""Independently match the exhaustive four-point scan to the known-parent exclusions."""
from pathlib import Path
from itertools import zip_longest
from collections import Counter
from hashlib import sha256
import json,sys,subprocess
ROOT=Path(__file__).resolve().parent

def key(line):
    return tuple(map(int,line.split()))
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
def audit(final):
    src=ROOT/'s4-orbits.txt';known={(i,t) for i,t,group in json.loads((ROOT/'known-485-projections.json').read_text())}
    checked={key(line)[:2] for line in (ROOT/'known-s4-novel.tsv').read_text().splitlines() if key(line)[3]==0}
    assert known==checked and len(known)==126
    can=set((ROOT/'../closure405/round-000-parents-485.txt').read_text().splitlines())
    verdict={};stages=[];expanded=0
    for name in ('first','retry','last'):
        rec=ROOT/('stage12-'+name)/'records.tsv'
        if not rec.is_file():break
        stats=Counter();n=0;total=0
        with src.open() as i,rec.open() as r:
            for line in r:
                if not line.endswith('\n'):break
                x=key(line);inp=key(next(i));assert x[:3]==inp[:3] and len(x)==7
                k=x[:2]
                if name=='first':assert k not in verdict;expanded+=x[2]
                else:assert verdict[k]==2
                verdict[k]=x[3];stats[x[3]]+=1;n+=1;total+=x[2]
            complete=not i.readline()
        stages.append([name,n,total,dict(stats),complete,digest(rec)])
        if not complete:break
        nxt=rec.parent/'retry.txt'
        if not nxt.is_file():break
        src=nxt
    positive={k for k,v in verdict.items() if v==1}
    pending={k for k,v in verdict.items() if v==2}
    novel=[]
    for i,t in sorted(positive):
        w=ROOT/'pair12-witness'/f'{i}-{t}.json'
        if not w.is_file():
            if final:raise ValueError('missing checked parent '+str(w))
            continue
        data=json.loads(w.read_text());assert data['edges']==485 and data['checked_foursets']==3060
        assert data['previously_excluded']==(data['canonical'] in can)
        if (i,t) not in checked:novel.append([i,t,data['previously_excluded']])
    result={'stages':stages,'orbits':len(verdict),'multiplicity':expanded,'pending':len(pending),
            'feasible_orbits':len(positive),'uncovered_18parents':novel}
    if final:
        assert len(verdict)==581687 and expanded==1743560 and not pending
        extra=ROOT/'extra-novel.tsv'
        if novel:
            proven={key(l)[:2] for l in extra.read_text().splitlines() if key(l)[3]==0}
            assert all((a,b) in proven for a,b,_ in novel)
        assert known<=positive
        result['complete_no_new_18parents']=True
        (ROOT/'summary-four-plus-69-69.json').write_text(json.dumps(result,indent=2),encoding='ascii')
    print(json.dumps(result,separators=(',',':')),flush=True)
if __name__=='__main__':audit('--final' in sys.argv)
