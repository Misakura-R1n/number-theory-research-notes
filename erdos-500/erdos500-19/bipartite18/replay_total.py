"""Rebuild every selected CNF and check the stored DRAT, regardless of its manifest verdict."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from hashlib import sha256
import argparse,json,subprocess
from outside_sat import formula

def replay(root,checker,limit):
    selected=(root/'reduced-17-3.txt').read_text().splitlines()
    assert len(selected)==3092
    count=0
    with TemporaryDirectory() as work:
        d=Path(work);cnf=d/'formula.cnf';drat=d/'proof.drat'
        for index,row in enumerate(selected):
            if limit is not None and index>=limit:break
            stage,core=row.split()
            with ZipFile(root/'total-deficit-drat'/('%04d.zip'%index)) as z:
                report=json.loads(z.read('result.json'));proof=z.read('proof.drat')
            assert report['core']==core and report['stage']==int(stage)
            clauses=formula(int(core,16),17,3,bool(int(stage)),False)
            nv=max(abs(v) for c in clauses for v in c)
            body=('p cnf %d %d\n'%(nv,len(clauses))+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode('ascii')
            assert sha256(body).hexdigest()==report['cnf_sha256']
            assert sha256(proof).hexdigest()==report['drat_sha256']
            cnf.write_bytes(body);drat.write_bytes(proof)
            verdict=subprocess.run([checker,cnf,drat],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            assert verdict.returncode==0 and b's VERIFIED' in verdict.stdout, (index,verdict.stdout)
            count+=1
    print(f'{count} DRAT certificates verified.')
if __name__=='__main__':
    here=Path(__file__).resolve().parent
    default=here.parents[1]/'erdos500-14'/'cert-chain-3-14'/'drat-trim.exe'
    p=argparse.ArgumentParser();p.add_argument('--limit',type=int);p.add_argument('--checker',type=Path,default=default)
    a=p.parse_args();replay(here,a.checker,a.limit)
