from pathlib import Path
import subprocess,sys,json
from collections import Counter
R=Path(__file__).resolve().parent
labels=['449','458','467','557','566']
def main(seed):
    needed=Counter()
    for label in labels:
        rows={}
        for l in (R/'color-covers'/f'special-{seed}-{label}.jsonl').read_text().splitlines():
            r=json.loads(l);rows[tuple(r[:4])]=r[5]
        needed.update(rows.values())
    for kind in ['actual','cover']:
        target=needed[kind+'-unsat'];old=-1
        while True:
            done=len(list((R/'special-drat').glob(f'{seed}-*-{kind}.json')))
            assert done<=target and done>old
            if done==target:break
            old=done
            proc=subprocess.run([sys.executable,'-X','utf8','-u',R/'special_proofs.py',str(seed),','.join(labels),kind],cwd=R)
            if proc.returncode and len(list((R/'special-drat').glob(f'{seed}-*-{kind}.json')))==done:
                raise RuntimeError(f'no checked proof file added, child status {proc.returncode}')
        print('completed',kind,target,flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
