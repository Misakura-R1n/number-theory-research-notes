"""Verify every saved edge by enumeration, then check an independently emitted DRAT proof."""
from array import array
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import os
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

stem=Path(sys.argv[1])
meta=json.loads(stem.with_suffix(".json").read_text())
size=meta["k"]
b=stem.with_suffix(".u16").read_bytes()
assert hashlib.sha256(b).hexdigest()==meta["edge_sha256"]
edges=array("H")
edges.frombytes(b)
assert len(edges)==meta["edges"]*size
lo,hi=meta["start"],meta["end"]
n=hi-lo+1
clauses=CardEnc.atleast(lits=list(range(1,n+1)),bound=meta["target"],encoding=EncType.seqcounter)
for i in range(0,len(edges),size):
    e=edges[i:i+size]
    assert len(set(e))==size and min(e)>=lo and max(e)<=hi
    sums={sum(e[j] for j in range(size) if (mask>>j)&1) for mask in range(1<<size)}
    assert len(sums)==1<<size
    clauses.append([-(v-lo+1) for v in e])
with tempfile.TemporaryDirectory(prefix="erdos963-drat-") as temp:
    out=Path(temp)
    cnf=out/"problem.cnf"
    proof=out/"proof.drat"
    clauses.to_file(str(cnf))
    if "--saved-proof" in sys.argv[2:]:
        proof.write_bytes(gzip.decompress(stem.with_suffix(".drat.gz").read_bytes()))
    else:
        with Solver(name="cadical195",bootstrap_with=clauses,with_proof=True) as solver:
            assert not solver.solve()
            proof.write_text("\n".join(solver.get_proof())+"\n",encoding="ascii")
    check=subprocess.run([os.environ.get("DRAT_TRIM", "drat-trim"),str(cnf),str(proof)],capture_output=True)
    text=check.stdout.decode(errors="replace")
    assert check.returncode==0 and "s VERIFIED" in text,text[-1000:]
    proof_bytes=proof.read_bytes()
    if "--saved-proof" not in sys.argv[2:]:
        stem.with_suffix(".drat.gz").write_bytes(gzip.compress(proof_bytes))
    result={"cnf_sha256":hashlib.sha256(cnf.read_bytes()).hexdigest(),
            "drat_sha256":hashlib.sha256(proof_bytes).hexdigest(),"proof_bytes":len(proof_bytes),
            "solver":"cadical195","checker":"drat-trim", "result":"VERIFIED",
            "checker_summary":text.splitlines()[-9:]}
    stem.with_suffix(".receipt.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)
