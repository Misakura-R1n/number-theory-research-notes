from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path
import json
from check_clone_extend17 import expand
from local_trades import search
root=Path(__file__).resolve().parent
def chase(pair):
    i,line=pair
    start,edges=expand(line);H=set(map(tuple,edges))
    record={'id':i,'initial':start,'best':start,'trades':[]}
    for target in range(start+1,575):
        for budget in (2,3,4):
            result=search(19,H,budget);win=result['witness']
            record['trades'].append((target,budget,result['nodes'],win is not None))
            if win:
                print('WIN',i,target,flush=True)
                H=set(map(tuple,win))
                assert len(H)==target and all(any(t not in H for t in combinations(q,3)) for q in combinations(range(19),4))
                record['best']=target;record['edges']=sorted(H);break
        else:break
    (root/'new405-trade-chase'/f'{i:03d}.json').write_text(json.dumps(record));return record['best']
if __name__=='__main__':
    from collections import Counter
    rows=(root/'clone-extension79.txt').read_text().splitlines()
    (root/'new405-trade-chase').mkdir(exist_ok=True)
    with ProcessPoolExecutor(max_workers=2) as ex:print(Counter(ex.map(chase,enumerate(rows))),flush=True)

