"""Independent verifier for positive starts in the covering certificate.

The solver's DFS is replaced with a Boolean cardinality constraint and a fresh
Glucose instance at each parameter value. Subset sums are recomputed.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import hashlib
import json
import struct
import sys
import tempfile

from pysat.card import CardEnc,EncType
from pysat.solvers import Solver


def check(file):
    raw=file.read_bytes()
    assert len(raw)>=8
    n,k=struct.unpack_from("<II",raw)
    assert 6<=k<=n<=63
    # If a/b is outside the following finite list, an unequal-cardinality
    # relation among at most six numbers is impossible. For the smaller side
    # there are at most two nonzero signs and for the imbalance at most four.
    expected={(a,b) for b in range(1,5) for a in range(1,2*(n-1)+1) if gcd(a,b)==1}
    expected.add((2*n+1,1))
    template=CardEnc.atleast(lits=list(range(1,n+1)),bound=k,encoding=EncType.totalizer)
    offset=8
    rows=0
    for _ in range(len(expected)):
        a,b,count=struct.unpack_from("<III",raw,offset)
        offset+=12
        assert (a,b) in expected
        expected.remove((a,b))
        clauses=[]
        for (mask,) in struct.iter_unpack("<Q",raw[offset:offset+8*count]):
            assert mask.bit_count()==6 and 0<mask<1<<n
            xs=[i for i in range(n) if mask>>i&1]
            nums=[a+b*i for i in xs]
            sums=set()
            for j in range(7):
                sums.update(map(sum,combinations(nums,j)))
            assert len(sums)==64,(a,b,xs)
            clauses.append([-(i+1) for i in xs])
        offset+=8*count
        with Solver(name="glucose4",bootstrap_with=template.clauses) as engine:
            engine.append_formula(clauses)
            assert not engine.solve(),(a,b,engine.get_model())
        rows+=count
    assert not expected and len(raw)==offset
    result={"N":n,"target":k,"verified_edges":rows,"solver":"glucose4",
            "cardinality_encoding":"totalizer","sha256":hashlib.sha256(raw).hexdigest()}
    file.with_suffix(".verified.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)


if __name__=="__main__":
    check(Path(sys.argv[1]))
