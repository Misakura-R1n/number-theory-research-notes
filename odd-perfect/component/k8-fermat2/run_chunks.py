from pathlib import Path
import subprocess,sys,time,json
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
dst=root/'factor-chunks'; gp='gp'
def run(path):
 idx=int(path.stem);target=path.with_suffix('.log');start=time.time()
 if target.exists() and any(l.startswith(f'COMPLETE {idx} ') for l in target.read_text().splitlines()):return
 tlog=target.with_suffix('.running')
 with tlog.open('wb') as f:subprocess.run([gp,'-q','-s','64M',str(Path('factor-chunks')/path.name).replace('\\','/')],stdout=f,stderr=f,check=True,cwd=root)
 t=tlog.read_bytes().replace(b'\0',b'').decode('utf8','replace')
 if '\x1b[0;31m' in t or not any(l.startswith(f'COMPLETE {idx} ') for l in t.splitlines()):raise RuntimeError(f'GP run failed: {t[-500:]}')
 target.write_text('\n'.join(l for l in t.splitlines() if l.startswith(('COMPLETE','SOLUTION')))+'\n',encoding='ascii')
 tlog.unlink()
 print(target.name,target.read_text().strip(),round(time.time()-start,1),'s',flush=True)
if __name__=='__main__':
 with ThreadPoolExecutor(max_workers=int(sys.argv[1])) as e:list(e.map(run,sorted(dst.glob('*.gp'))))
