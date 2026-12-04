from pathlib import Path
import os, subprocess, time
p=Path(__file__).resolve().parent
out=p/'olean'
env=os.environ.copy()
env['LEAN_PATH']=str(out)+os.pathsep+env.get('LEAN_PATH','')
for module in ['Conjectures.Goldbach.MertensSmallRangeCert','Conjectures.Cuts.Task405ad22f3ddbf08b772029c0','Conjectures.Cuts.Task13c79ee6587a766928235438']:
    dst=out.joinpath(*module.split('.')).with_suffix('.olean')
    dst.parent.mkdir(parents=True,exist_ok=True)
    file=Path(*module.split('.')).with_suffix('.lean')
    print('START',module,flush=True)
    start=time.monotonic()
    with (p/(file.stem+'.log')).open('w',encoding='utf8') as log:
        try:
            result=subprocess.run(['lean','-j','2','-o',str(dst),str(file)],env=env,stdout=log,stderr=subprocess.STDOUT,timeout=540)
            print('DONE',module,result.returncode,round(time.monotonic()-start,1),'s',flush=True)
        except subprocess.TimeoutExpired:
            print('TIME LIMIT for local trial',module,flush=True)
