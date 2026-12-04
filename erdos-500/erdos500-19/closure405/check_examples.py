"""Replay two new seeds through the unpruned historical enumerator."""
import json
import sqlite3
from close import HERE, maximal

def main():
    db=sqlite3.connect(f'file:{(HERE/"closure.sqlite").as_posix()}?mode=ro',uri=True)
    examples=[]
    for x in (0,1):
        row=db.execute("""
            SELECT f.seed,f.models FROM forward f JOIN seed s ON f.seed=s.mask WHERE
            f.total=484 AND s.level=1 AND EXISTS(
              SELECT i.parent FROM incidence i JOIN parent p ON p.mask=i.parent WHERE
              i.seed=s.mask AND p.total=484 AND p.level=1
            )=? ORDER BY f.models DESC, f.seed LIMIT 1""",(x,)).fetchone()
        seed,n=row
        nodes,links=maximal.raw_links(int(seed,16),True)
        assert len(links)==n
        examples.append(dict(seed=seed,introduced_parent=bool(x),raw_links=n,production_nodes=nodes))
    (HERE/'example-replays.json').write_text(json.dumps(examples,indent=2),encoding='utf8')
    print([(x['introduced_parent'],x['raw_links']) for x in examples],flush=True)

if __name__=='__main__':main()
