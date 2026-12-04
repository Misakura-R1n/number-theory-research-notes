from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED,ZipFile
from time import perf_counter
import argparse,json,subprocess,sys,os
from outside_sat import formula, Cadical195
here=Path(__file__).resolve().parent
checker=here.parents[1]/'erdos500-14'/'cert-chain-3-14'/'drat-trim.exe'
def run(limit=None):
    start=perf_counter();out=here/'total-deficit-drat';out.mkdir(exist_ok=True)
    rows=[]
    for i,row in enumerate((here/'reduced-17-3.txt').read_text().splitlines()):
        if limit is not None and i>=limit:break
        stage,data=row.split();dest=out/('%04d.zip'%i)
        if dest.exists():
            with ZipFile(dest) as z:report=json.loads(z.read('result.json'))
            assert report['core']==data and report['stage']==int(stage) and report['verified'] is True
            with ZipFile(dest) as z:assert sha256(z.read('proof.drat')).hexdigest()==report['drat_sha256']
            rows.append(report);continue
        clauses=formula(int(data,16),17,3,bool(int(stage)),False)
        nv=max(abs(v) for c in clauses for v in c)
        cnf=('p cnf %d %d\n'%(nv,len(clauses))+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode('ascii')
        with Cadical195(bootstrap_with=clauses,with_proof=True) as solver:
            assert not solver.solve()
            proof=('\n'.join(solver.get_proof())+'\n').encode('ascii')
        with TemporaryDirectory(dir=out) as temp:
            root=Path(temp);f=root/'formula.cnf';p=root/'proof.drat'
            f.write_bytes(cnf);p.write_bytes(proof)
            test=subprocess.run([checker,f,p],capture_output=True)
            if test.returncode or b's VERIFIED' not in test.stdout:raise RuntimeError(test.stdout)
        report=dict(core=data,stage=int(stage),cnf_sha256=sha256(cnf).hexdigest(),drat_sha256=sha256(proof).hexdigest(),bytes=len(proof),verified=True)
        with ZipFile(dest.with_suffix('.tmp'),'w',ZIP_DEFLATED) as z:
            z.writestr('proof.drat',proof);z.writestr('result.json',json.dumps(report))
        dest.with_suffix('.tmp').replace(dest);rows.append(report)
    summary=dict(cases=len(rows),by_stage=dict(Counter(r['stage'] for r in rows)),drat_bytes=sum(r['bytes'] for r in rows),seconds=round(perf_counter()-start,2))
    print(summary,flush=True)
    if limit is None:
        assert len(rows)==3092
        (out/'manifest.json').write_text(json.dumps(dict(summary=summary,results=rows)),encoding='utf8')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--limit',type=int);a.add_argument('--collect',action='store_true');args=a.parse_args()
    if args.limit or args.collect:
        run(args.limit)
        if args.limit:os._exit(0)
    else:
        for end in range(300,3092+300,300):
            step=min(end,3092)
            if not (here/'total-deficit-drat'/('%04d.zip'%(step-1))).exists():
                result=subprocess.run([sys.executable,__file__,'--limit',str(step)])
                if result.returncode and not all((here/'total-deficit-drat'/('%04d.zip'%j)).is_file() for j in range(step)):
                    raise RuntimeError(f'Incomplete certification through {step}, subprocess returned {result.returncode}')
        run()
