from hashlib import sha256
from collections import Counter
from pathlib import Path
import json,sys
import search as s

def main(n,seedfile,edits,tag):
    seeds=[int(v,16) for v in Path(seedfile).read_text().splitlines()]
    out=s.HERE/'new.jsonl';known=s.fixed|{int(json.loads(l)['mask'],16) for l in out.read_text().splitlines()};initial=len(known)
    todo=[];stats=Counter();seen=set();canseen=set()
    for line in Path(edits).open():
        z=list(map(int,line.split()));assert len(z)==2*n+1
        i=z[0];add=z[1:n+1];rem=z[n+1:];src=seeds[i];key=(i,*add,*rem)
        assert key not in seen;seen.add(key)
        assert all(src>>a&1==0 for a in add) and all(src>>h&1 for h in rem)
        raw=(src&~sum(1<<h for h in rem))|sum(1<<a for a in add)
        assert raw.bit_count()==405 and all(raw&b!=b for b in s.four)
        can=s.cat.canon(raw);canseen.add(can)
        if can not in known:
            assert s.save(raw,src,add,rem,known,out)
            todo.append(can)
    (s.HERE/(tag+'-new.txt')).write_text(''.join(format(h,'x')+'\n' for h in todo))
    result=dict(arity=n,seeds=len(seeds),initial=initial,labelled=len(seen),canonical=len(canseen),new=len(todo),sha256=sha256(Path(edits).read_bytes()).hexdigest())
    (s.HERE/(tag+'-summary.json')).write_text(json.dumps(result,indent=2));print(result,flush=True)
if __name__=='__main__':main(int(sys.argv[1]),*sys.argv[2:])
