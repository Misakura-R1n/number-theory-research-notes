"""Recheck the twelve cores, all multiplicities and decision receipts, and replay the solver."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

from new12_batch13 import igraph

HERE = Path(__file__).resolve().parent
ROOT = HERE / "new-12-c13-15"
TRADE = HERE.parent / "new405-trades"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def audit_core(index, code, manifest, temp):
    triples = list(combinations(range(17), 3))
    mask = int(code, 16)
    edges = {t for pos, t in enumerate(triples) if mask >> pos & 1}
    assert len(edges) == mask.bit_count() == 405
    assert all(any(t not in edges for t in combinations(q, 3)) for q in combinations(range(17), 4))
    missing = set(triples) - edges
    graph = igraph.Graph(17 + len(missing), [(v, 17 + j) for j, t in enumerate(sorted(missing)) for v in t])
    gens = [p[:17] for p in graph.automorphism_group(color=[0]*17 + [1]*len(missing))]
    assert all({tuple(sorted(p[v] for v in t)) for t in edges} == edges for p in gens)
    label = f"{index:04d}"
    source = [tuple(map(int, line.split())) for line in (ROOT / "inputs" / (label + ".txt")).read_text().splitlines()]
    covered = set()
    for seed, subset, mult in source:
        assert seed == index and subset.bit_count() == 4
        orbit = {subset}
        stack = [subset]
        while stack:
            current = stack.pop()
            for perm in gens:
                other = sum(1 << perm[v] for v in range(17) if current >> v & 1)
                if other not in orbit:
                    orbit.add(other)
                    stack.append(other)
        assert len(orbit) == mult and covered.isdisjoint(orbit)
        covered.update(orbit)
    assert covered == {sum(1 << v for v in q) for q in combinations(range(17), 4)}
    pending = source
    hardest = None
    totals = Counter()
    for stage in manifest["stages"]:
        if not pending:
            break
        folder = ROOT / stage["stage"]
        path = folder / (label + ".tsv")
        receipt = json.loads((folder / (label + ".json")).read_bytes())
        record = [tuple(map(int, line.split())) for line in path.read_bytes().splitlines()]
        assert digest(path) == receipt["sha256"] and len(record) == receipt["rows"]
        assert [r[:3] for r in record] == pending
        assert all(len(r) == 9 and r[3] in (0, 2) and ((r[5] > r[4]) == (r[3] == 2)) for r in record)
        assert sum(r[3] == 0 for r in record) == receipt["unsat"]
        assert sum(r[3] == 2 for r in record) == receipt["unresolved"]
        assert sum(r[5] for r in record) == receipt["nodes"]
        for row in record:
            if row[3] == 0:
                totals["orbits"] += 1
                totals["labelled"] += row[2]
                if hardest is None or row[5] > hardest[5]:
                    hardest = row
        pending = [r[:3] for r in record if r[3] == 2]
    assert not pending and totals["labelled"] == 2380 and totals["orbits"] == len(source)
    inp = temp / (label + ".txt")
    replay = temp / (label + ".tsv")
    inp.write_text(" ".join(map(str, hardest[:3])) + "\n")
    subprocess.run([HERE / "enumerate13.exe", code, inp, "0", str(hardest[4]), replay, temp / "candidate"], check=True)
    assert tuple(map(int, replay.read_text().split())) == hardest
    key = sha256(code.encode()).hexdigest()
    for target in (484, 485):
        receipt = json.loads((TRADE / "projections" / f"{target}-{key}.json").read_bytes())
        assert receipt["complete"] and receipt["source"] == code and receipt["total"] == target
        assert receipt["models"] == 0 and receipt["children"] == []
    return dict(totals, replay_nodes=hardest[5], replay_T=hardest[1])


def main():
    cores = (ROOT / "cores.txt").read_text().splitlines()
    assert cores == sorted(set((TRADE / "radius4-new.txt").read_text().splitlines())) and len(cores) == 12
    assert set(cores).isdisjoint((HERE / "new-107-c13" / "cores.txt").read_text().splitlines())
    assert set(cores).isdisjoint((HERE / "seeds17.txt").read_text().splitlines())
    manifest = json.loads((ROOT / "complete.json").read_bytes())
    with TemporaryDirectory() as scratch:
        temp = Path(scratch)
        per_core = [audit_core(i, code, manifest, temp) for i, code in enumerate(cores)]
        assert sum(r["orbits"] for r in per_core) == manifest["orbits"] == 11707
        assert sum(r["labelled"] for r in per_core) == manifest["labelled"] == 28560
        for k, n in ((3, 8160), (2, 1632)):
            stem = f"csp-{17-k}-0-12"
            subprocess.run([HERE / "project_csp.exe", ROOT / "cores.txt", str(k), "0", "12", "120000000", "0"], cwd=temp, check=True)
            for suffix in ("-pending.txt", "-rows.bin"):
                assert (ROOT / (stem + suffix)).read_bytes() == (temp / (stem + suffix)).read_bytes()
            assert (temp / (stem + "-pending.txt")).stat().st_size == 0
            assert (temp / (stem + "-rows.bin")).read_bytes() == bytes(n)
    summary = {"c13_per_core": per_core, "c13_orbits": 11707, "c13_labelled": 28560,
               "c14_labelled": 8160, "c15_labelled": 1632,
               "stage_c13": manifest["stages"], "c14_c15_full_replay": True,
               "sha256": {str(p.relative_to(HERE)): digest(p) for p in
                          [ROOT / "cores.txt", HERE / "new12_batch13.py", HERE / "enumerate13.cpp",
                           HERE / "project_csp.cpp", HERE / "csp_seed.hpp", HERE / "enumerate13.exe",
                           HERE / "project_csp.exe", Path(__file__).resolve()]}}
    (ROOT / "independent-audit.json").write_text(json.dumps(summary, indent=2))
    print("Audited 11707 c13 orbits, 28560 labelled; replayed 12 hardest terminal rows and all 9792 c14/c15 assignments.")


if __name__ == "__main__":
    main()
