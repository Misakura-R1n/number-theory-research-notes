"""Independently certify that every listed 13-vertex class blocks 221 edges.

Variables indexed by pairs denote MISSING link edges. Each old triple gives
a positive 3-clause. At most 31 missing pairs permit at least 47 new edges.
A target 14-vertex graph has minimum degree at least 47 by ex(13)=174.
Each cardinality condition is expanded by a one-directional prefix counter.
The independently checked DRAT certificate is relative to the emitted CNF.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
RUNTIME = Path(os.environ["TEMP"]) / "erdos963-sat-runtime"
sys.path.insert(0, str(RUNTIME))
from pysat.solvers import Solver


class MissingPairFormula:
    def __init__(self, vertices=13):
        self.pair_ids = {pair: i + 1 for i, pair in enumerate(combinations(range(vertices), 2))}
        self.variables = len(self.pair_ids)
        self.clauses = []

    def at_most(self, xs, bound):
        if bound < 0:
            self.clauses.append([])
            return
        if bound >= len(xs):
            return
        previous = []
        for x in xs:
            length = min(bound + 1, len(previous) + 1)
            current = list(range(self.variables + 1, self.variables + 1 + length))
            self.variables += length
            self.clauses.append([-x, current[0]])
            for j, old in enumerate(previous):
                self.clauses.append([-old, current[j]])
                if j + 1 < length:
                    self.clauses.append([-x, -old, current[j + 1]])
            previous = current
        self.clauses.append([-previous[-1]])

    def add_constraints(self, mask):
        all_triples = list(combinations(range(13), 3))
        if mask < 0 or mask >= 1 << len(all_triples) or mask.bit_count() != 174:
            raise ValueError("Expected a 13-vertex 174-edge mask")
        edges = {t for i, t in enumerate(all_triples) if mask & (1 << i)}
        if any(all(t in edges for t in combinations(q, 3)) for q in combinations(range(13), 4)):
            raise ValueError("Input contains a tetrahedron")
        for edge in sorted(edges):
            self.clauses.append([self.pair_ids[p] for p in combinations(edge, 2)])
        self.at_most(list(self.pair_ids.values()), 31)
        for v in range(13):
            degree = sum(v in t for t in edges)
            self.at_most([var for pair, var in self.pair_ids.items() if v in pair], degree+12-47)
        return edges

    def as_bytes(self):
        return (f"p cnf {self.variables} {len(self.clauses)}\n" + "".join(
            " ".join(map(str, clause)) + " 0\n" for clause in self.clauses)).encode("ascii")


def verify_one(job):
    mask, out = job
    start = monotonic()
    name = sha256(str(mask).encode("ascii")).hexdigest()[:20]
    base = Path(out) / name
    formula = MissingPairFormula()
    edges = formula.add_constraints(mask)
    cnf = formula.as_bytes()
    base.with_suffix(".cnf").write_bytes(cnf)
    with Solver(name="cadical153", bootstrap_with=formula.clauses, with_proof=True) as solver:
        if solver.solve():
            missing = set(solver.get_model())
            result_edges = edges | {(*p, 13) for p, x in formula.pair_ids.items() if x not in missing}
            assert len(result_edges) >= 221 and all(
                any(t not in result_edges for t in combinations(q, 3))
                for q in combinations(range(14), 4))
            record = {"result": "SAT", "edges": sorted(result_edges)}
        else:
            proof = ("\n".join(solver.get_proof()) + "\n").encode("ascii")
            base.with_suffix(".drat").write_bytes(proof)
            checked = subprocess.run([str(RUNTIME / "drat-trim.exe"), str(base.with_suffix(".cnf")),
                                      str(base.with_suffix(".drat"))], stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT)
            verified = checked.returncode == 0 and b"s VERIFIED" in checked.stdout
            base.with_suffix(".log").write_bytes(checked.stdout)
            if not verified:
                raise RuntimeError(f"DRAT audit failed for {name}: {checked.stdout[-300:]!r}")
            record = {"result": "UNSAT verified", "proof_sha256": sha256(proof).hexdigest(),
                      "proof_bytes": len(proof), "conflicts": solver.accum_stats()["conflicts"]}
    record.update(mask=f"{mask:x}", file_prefix=name, cnf_sha256=sha256(cnf).hexdigest(),
                  elapsed=round(monotonic()-start, 3))
    base.with_suffix(".json").write_text(json.dumps(record), encoding="utf8")
    return record


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--input", type=Path, default=HERE / "level-13.txt")
    parser.add_argument("--output", type=Path, default=HERE / "cert-13-14")
    opts = parser.parse_args()
    opts.output.mkdir(exist_ok=True)
    raw = opts.input.read_bytes()
    masks = [int(row, 16) for row in raw.splitlines() if row]
    if not masks or len(masks) != len(set(masks)):
        raise ValueError("Expected distinct nonempty list of parent masks")
    with ProcessPoolExecutor(opts.workers) as pool:
        records = list(pool.map(verify_one, ((v, opts.output) for v in masks)))
    manifest = {"input_sha256": sha256(raw).hexdigest(), "parents": len(masks),
                "results": dict(Counter(r["result"] for r in records)), "records": records}
    (opts.output / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf8")
    print({k: v for k, v in manifest.items() if k != "records"}, flush=True)


if __name__ == "__main__":
    main()
