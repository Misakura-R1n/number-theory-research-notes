"""Generate checked DRAT certificates for exceptional-color cases left by the rational bounds."""
import gzip,json,subprocess,sys
from hashlib import sha256
from tempfile import TemporaryDirectory
from collections import Counter
from pathlib import Path
from special_color import ROOT,Special,T,Cadical195
from pysat.solvers import Glucose4

def main(seed,labels,kind):
    out=ROOT/'special-drat';out.mkdir(exist_ok=True)
    checker=ROOT/'../../erdos500-14/cert-chain-3-14/drat-trim.exe'
    h=int((ROOT/'../../erdos500-17/level-16.txt').read_text().splitlines()[seed],16);g=Special(h)
    fresh=0
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'a.cnf';drat=Path(tmp)/'a.drat'
        for label in labels:
            raw=ROOT/'color-covers'/f'special-{seed}-{label}.jsonl'
            if not raw.is_file():continue
            latest={}
            for line in raw.read_text().splitlines():
                x=json.loads(line);latest[tuple(x[:4])]=x
            checks=Counter()
            for key,r in latest.items():
                if r[5]!=kind+'-unsat':continue
                stem=f'{seed}-{label}-'+('-'.join(map(str,key)))+'-'+kind
                receipt=out/(stem+'.json');proof_file=out/(stem+'.drat.gz')
                if receipt.is_file():
                    data=json.loads(receipt.read_text());assert sha256(proof_file.read_bytes()).hexdigest()==data['zip'];checks['previous']+=1;continue
                clauses=g.sat(g.data(*key),kind=='actual',0,assemble_only=True)
                nv=max(abs(x) for row in clauses for x in row)
                cnf.write_bytes((f'p cnf {nv} {len(clauses)}\n'+''.join(' '.join(map(str,row))+' 0\n' for row in clauses)).encode())
                solver_type=Cadical195 if kind=='actual' else Glucose4
                with solver_type(bootstrap_with=clauses,with_proof=True) as sl:
                    sl.conf_budget(4000000);ans=sl.solve_limited()
                    if ans is None:checks['pending']+=1;continue
                    assert ans is False
                    proof=sl.get_proof()
                data=('\n'.join(proof)+'\n').encode();drat.write_bytes(data)
                run=subprocess.run([checker,cnf,drat],capture_output=True,timeout=600)
                assert b's VERIFIED' in run.stdout,run.stdout[-1000:]
                compressed=gzip.compress(data,compresslevel=5,mtime=0);proof_file.write_bytes(compressed)
                receipt.write_text(json.dumps(dict(cnf=sha256(cnf.read_bytes()).hexdigest(),proof=sha256(data).hexdigest(),zip=sha256(compressed).hexdigest(),rows=len(proof)),separators=(',',':')))
                checks['verified']+=1
                fresh+=1
                if fresh==100:
                    print('verified batch',fresh,flush=True);return
            print(seed,label,kind,dict(checks),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2].split(','),sys.argv[3])
