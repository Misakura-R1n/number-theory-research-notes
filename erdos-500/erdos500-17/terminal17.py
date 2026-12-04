"""Produce and replay DRAT certificates for the 958 terminal link problems."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from zipfile import ZIP_DEFLATED, ZipFile

from larger import HERE, PREVIOUS, ladder
from verify_13_links import MissingPairFormula, Solver


def make_formula(parent, total):
    E = ladder.triples(16,parent)
    assert len(E)==335
    f=MissingPairFormula(16)
    extra=total-len(E)
    for e in E:
        f.clauses.append([f.pair_ids[p] for p in combinations(e,2)])
    f.at_most(list(f.pair_ids.values()),120-extra)
    for v in range(16):
        degree=sum(v in e for e in E)
        f.at_most([i for p,i in f.pair_ids.items() if v in p],15+degree-extra)
    return f


def validate_sat(parent,f,model,target):
    E=set(ladder.triples(16,parent))
    values=set(model)
    E.update((*p,16) for p,i in f.pair_ids.items() if -i in values)
    assert len(E)>=target
    assert all(any(e not in E for e in combinations(q,3)) for q in combinations(range(17),4))
    if target>=406:
        from certificate import encode
        (HERE/'terminal17/witness.json').write_text(json.dumps(dict(n=17,edges=sorted(E),
            mask=str(encode(17,sorted(E))))),encoding='utf8')
        raise RuntimeError('Found and validated a counterexample')


def certify(arg):
    idx,parent=arg
    out=HERE/'terminal17'
    dest=out/f'{idx:04}.zip'
    f=make_formula(parent,406)
    cnf=f.as_bytes()
    csum=sha256(cnf).hexdigest()
    if dest.is_file():
        with ZipFile(dest) as archive:
            row=json.loads(archive.read('result.json'))
            if row['parent']==format(parent,'x') and row['cnf']==csum and sha256(archive.read('proof.drat')).hexdigest()==row['proof']:
                return row
    start=monotonic()
    with Solver(name='cadical153',bootstrap_with=f.clauses,with_proof=True) as s:
        if s.solve():
            validate_sat(parent,f,s.get_model(),406)
        proof=('\n'.join(s.get_proof())+'\n').encode('ascii')
    with TemporaryDirectory(dir=out) as tmp:
        root=Path(tmp)
        cnfpath,dratpath=root/'problem.cnf',root/'proof.drat'
        cnfpath.write_bytes(cnf)
        dratpath.write_bytes(proof)
        checked=subprocess.run([PREVIOUS/'cert-chain-3-14/drat-trim.exe',cnfpath,dratpath],
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        assert checked.returncode==0 and b's VERIFIED' in checked.stdout
    row=dict(id=idx,parent=format(parent,'x'),cnf=csum,proof=sha256(proof).hexdigest(),
             bytes=len(proof),result='UNSAT VERIFIED',seconds=round(monotonic()-start,2))
    temp=dest.with_suffix('.tmp')
    with ZipFile(temp,'w',ZIP_DEFLATED) as z:
        z.writestr('proof.drat',proof)
        z.writestr('result.json',json.dumps(row))
    temp.replace(dest)
    return row


def positive_control():
    zones=[0]*5+[1]*6+[2]*6
    def present(t):
        c=[sum(zones[v]==i for v in t) for i in range(3)]
        return max(c)==1 or any(c[i]==2 and c[(i+1)%3]==1 for i in range(3))
    E=[t for t in combinations(range(17),3) if present(t)]
    point=min(range(17),key=lambda v:sum(v in e for e in E))
    old=[tuple(v-(v>point) for v in t) for t in E if point not in t]
    assert len(E)==405 and len(old)==335
    parent=ladder.canonical(16,old)
    f=make_formula(parent,405)
    with Solver(name='cadical153',bootstrap_with=f.clauses) as s:
        assert s.solve()
        validate_sat(parent,f,s.get_model(),405)


def main(workers, limit):
    folder=HERE/'terminal17'
    folder.mkdir(exist_ok=True)
    positive_control()
    raw=(HERE/'level-16.txt').read_bytes()
    masks=[int(k,16) for k in raw.split()]
    assert len(set(masks))==len(masks)==958
    if limit:
        masks=masks[:limit]
    with ProcessPoolExecutor(workers) as pool:
        records=list(pool.map(certify,enumerate(masks)))
    result=dict(input_sha256=sha256(raw).hexdigest(),parents=len(records),
                verified=sum(r['result']=='UNSAT VERIFIED' for r in records),positive_control=405,records=records)
    (folder/('manifest.json' if not limit else f'sample-{limit}.json')).write_text(json.dumps(result),encoding='utf8')
    print(result['parents'],result['verified'],sum(r['bytes'] for r in records),flush=True)


if __name__=='__main__':
    main(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 0)
