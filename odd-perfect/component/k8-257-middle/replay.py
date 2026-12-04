import hashlib,json,subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from collections import Counter
from bands import known
def run(p):
    before=Path(f'q{p}.json');r=json.loads(before.read_text())
    name=f'replay/q{p}'
    out=subprocess.check_output(['geo-tail-local.exe',f'q{p}-sections.txt',str(r['cap']),name],text=True)
    st={k:int(v) for w in out.split() for k,v in [w.split('=')]}
    assert st==r['stats']
    for suf in ['-deferred.txt','-hits.txt']:
        assert Path(name+suf).read_bytes()==Path(f'q{p}'+suf).read_bytes()
    return st
def main():
    import time
    Path('replay').mkdir(exist_ok=True)
    left=set(known());total=Counter()
    with ThreadPoolExecutor(max_workers=2) as ex:
        while left:
            now=[p for p in sorted(left) if Path(f'q{p}.json').exists()]
            if not now:
                time.sleep(1);continue
            for i,r in zip(now,ex.map(run,now)):
                total.update(r);left.remove(i)
    Path('replay.json').write_text(json.dumps(dict(binary=hashlib.sha256(Path('geo-tail-local.exe').read_bytes()).hexdigest(),source=hashlib.sha256(Path('geo-tail.cpp').read_bytes()).hexdigest(),prefixes=607,stats=total),indent=2)+'\n')
    print(total,flush=True)
if __name__=='__main__':main()
