from pathlib import Path
from collections import Counter
from itertools import combinations
from hashlib import sha256
import json,sys
import extend_new as ex

def main(src,tag):
    old=json.loads((ex.BASE/'two-extra-links/catalogue.json').read_text())
    ids={s:i for i,s in enumerate(old['parents'])}
    single={r['canonical'] for r in json.loads((ex.BASE/'../p519/single-extra/classification.json').read_text())['classes']}
    e18=[int(l,16) for l in (ex.HERE/'extremal18.txt').read_text().splitlines()]
    seen={};hist=Counter()
    for line in Path(src).open():
        i,path,step,d,h=line.split();i=int(i);raw=int(h,16);d=int(d);assert (raw&~e18[i]).bit_count()==d and d>=3
        can=ex.project17.cat18.canon(raw);code=format(can,'x');hist['labelled']+=1
        if code in seen:continue
        E=ex.project17.cat18.as_set(can)
        assert len(E)==484 and all(any(t not in E for t in combinations(q,3)) for q in combinations(range(18),4))
        assert min(sum(v in t for t in E) for v in range(18))>=80
        assert all(e in E or any(all(tuple(sorted((*p,x))) in E for p in combinations(e,2)) for x in range(18) if x not in e) for e in combinations(range(18),3))
        if code in ids:
            j=ids[code];record=json.loads((ex.BASE/'two-extra-links'/f'parent-{j}-574.json').read_text());assert record['answer']=='UNSAT'
            status={'kind':'prior-two','id':j}
        elif code in single:status={'kind':'prior-one'}
        else:status=ex.terminal(can)
        hist[status['kind']]+=1;seen[code]=dict(source=i,path=int(path),step=int(step),added=d,status=status)
    out={'states':hist,'parents':seen,'input':sha256(Path(src).read_bytes()).hexdigest()}
    (ex.HERE/f'{tag}-terminals.json').write_text(json.dumps(out,separators=(',',':')))
    print(dict(hist),flush=True)
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
