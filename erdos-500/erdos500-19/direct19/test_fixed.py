from two_new_sat import *
from hashlib import sha256
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED,ZipFile
from collections import Counter
import json,subprocess,sys
root=Path(__file__).resolve().parent
drat=root.parents[1]/'erdos500-14/cert-chain-3-14/drat-trim.exe'

def run(stem,budget):
    inputs=[tuple(s.split()[:3]) for s in Path(stem+'-remaining.txt').read_text().splitlines()]
    graphs=[int(s,16) for s in Path('seeds17.txt').read_text().splitlines()]
    out=Path(stem+'-sat');out.mkdir(exist_ok=True)
    counts=Counter();unknown=[];t0=perf_counter()
    for idx,(sid,tt,orbit) in enumerate(inputs):
        i,U=int(sid),int(tt);dest=out/('%04d-%05x.zip'%(i,U))
        if dest.is_file():counts['verified']+=1;continue
        R={v for v in range(17) if not(U>>v&1)};r=len(R);mask=graphs[i]
        rows=make(mask,r,R)
        with Cadical195(bootstrap_with=rows,with_proof=True) as sol:
            sol.conf_budget(budget);result=sol.solve_limited()
            if result is None:unknown.append([i,U]);counts['budget']+=1;continue
            if result:
                model=set(sol.get_model());H={t for j,t in enumerate(T) if mask>>j&1}
                for q,p in enumerate(P):
                    if q+1 in model:H.add((*p,17))
                    if len(P)+q+1 in model:H.add((*p,18))
                H.update((v,17,18) for v in R)
                assert len(H)>=574 and all(any(t not in H for t in combinations(k,3)) for k in combinations(range(19),4))
                (out/'19-witness.json').write_text(json.dumps(dict(edges=sorted(H),seed=i,R=sorted(R))));raise RuntimeError('validated counterexample')
            proof=('\n'.join(sol.get_proof())+'\n').encode('ascii')
        nv=max(abs(l) for row in rows for l in row)
        body=('p cnf %d %d\n'%(nv,len(rows))+''.join(' '.join(map(str,row))+' 0\n' for row in rows)).encode('ascii')
        with TemporaryDirectory(dir=out) as temp:
            a=Path(temp)/'model.cnf';b=Path(temp)/'proof.drat';a.write_bytes(body);b.write_bytes(proof)
            v=subprocess.run([drat,a,b],capture_output=True)
            assert v.returncode==0 and b's VERIFIED' in v.stdout
        report=dict(seed=i,T=U,orbit=int(orbit),cnf_sha256=sha256(body).hexdigest(),drat_sha256=sha256(proof).hexdigest(),verified=True)
        with ZipFile(dest.with_suffix('.tmp'),'w',ZIP_DEFLATED) as z:z.writestr('proof.drat',proof);z.writestr('report.json',json.dumps(report))
        dest.with_suffix('.tmp').replace(dest);counts['verified']+=1
    print(dict(counts),round(perf_counter()-t0,2),flush=True)
    (out/'status.json').write_text(json.dumps(dict(counts=dict(counts),unknown=unknown)),encoding='utf8')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
