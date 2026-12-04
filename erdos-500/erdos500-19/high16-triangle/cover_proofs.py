"""Create and independently check one DRAT proof per Boolean-cover exception."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import subprocess,gzip,json,sys
from complete_color import ROOT,T,formula
from pysat.solvers import Glucose4

def main(seed):
    path=ROOT/'color-covers'
    checker=ROOT/'../../erdos500-14/cert-chain-3-14/drat-trim.exe'
    h=int((ROOT/'../../erdos500-17/level-16.txt').read_text().splitlines()[seed],16)
    E=[e for j,e in enumerate(T) if h>>j&1]
    entries=[]
    with TemporaryDirectory() as tmp:
        root=Path(tmp);cnf=root/'input.cnf';drat=root/'proof.drat'
        for label in ('448','457','466','556'):
            for line in gzip.open(path/f'{seed}-{label}.jsonl.gz','rt'):
                a,b,c,m,w=json.loads(line)
                if w is not None:continue
                clauses,_=formula(E,(a,b,c),None)
                nv=max(abs(v) for cl in clauses for v in cl)
                cnf.write_bytes((f'p cnf {nv} {len(clauses)}\n'+''.join(' '.join(map(str,cl))+' 0\n' for cl in clauses)).encode())
                with Glucose4(bootstrap_with=clauses,with_proof=True) as sl:
                    if sl.solve():
                        entries.append([label,a,b,c,'cover-sat']);continue
                    proof=sl.get_proof()
                data=('\n'.join(proof)+'\n').encode();drat.write_bytes(data)
                run=subprocess.run([checker,cnf,drat],capture_output=True,timeout=120)
                assert b's VERIFIED' in run.stdout,run.stdout[-1000:]
                fn=path/f'proof-{seed}-{label}-{a}-{b}.drat.gz'
                fn.write_bytes(gzip.compress(data,mtime=0))
                entries.append([label,a,b,c,m,sha256(cnf.read_bytes()).hexdigest(),sha256(data).hexdigest(),len(proof)])
    (path/f'proofs-{seed}.json').write_text(json.dumps(entries,separators=(',',':')))
    print('DRAT verified',len([e for e in entries if len(e)==8]),'of',len(entries),flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
