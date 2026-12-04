from pathlib import Path
from collections import Counter
from hashlib import sha256
import json,sys
import search as s

def main(candidates,seeds,tag):
    parentinput=Path(seeds).read_text().splitlines()
    data=Path(candidates);newfile=s.HERE/'new.jsonl';rows=[json.loads(l) for l in newfile.read_text().splitlines()]
    previous=s.fixed|{int(r['mask'],16) for r in rows};new=[];canonical=Counter();facts=Counter()
    for l in data.open():
        i,w,step,repair,code=l.split();h=int(code,16)
        assert h.bit_count()==405 and h>>int(repair)&1
        can=s.cat.canon(h);canonical[can]+=1
        if can in previous:continue
        assert all(h&f!=f and can&f!=f for f in s.four);deg,_=s.structure(can);assert min(deg)>=71
        v=dict(mask=format(can,'x'),origin=tag,source=parentinput[int(i)],walk=int(w),step=int(step),
               final_repair=int(repair),raw=code,degree=sorted(deg),foursets=len(s.four))
        with newfile.open('a') as f:f.write(json.dumps(v,separators=(',',':'))+'\n')
        previous.add(can);new.append(can)
    dest=s.HERE/(tag+'-new.txt');dest.write_text(''.join(format(z,'x')+'\n' for z in new))
    report=dict(labelled=sum(canonical.values()),classes=len(canonical),new=len(new),candidate_sha256=sha256(data.read_bytes()).hexdigest(),seed_sha256=sha256(Path(seeds).read_bytes()).hexdigest())
    (s.HERE/(tag+'-summary.json')).write_text(json.dumps(report,indent=2));print(report,flush=True)
if __name__=='__main__':main(*sys.argv[1:])
