"""Certify coverage of every 12-to-13 extension of a listed dense parent.

For every possible link the saved witness is an explicit permutation onto a
listed 13-vertex representative. A fresh final SAT run certifies that no
additional link survives after blocking the listed assignments. The DRAT
stream is checked by an external program and saved inside a batch zip.
"""

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile, ZIP_DEFLATED, BadZipFile

from verify_13_links import HERE, RUNTIME, MissingPairFormula, Solver


TRIPLES12 = tuple(combinations(range(12), 3))
TRIPLES13 = tuple(combinations(range(13), 3))
IDS13 = {t: i for i, t in enumerate(TRIPLES13)}


class PointGraph:
    def __init__(self, mask):
        self.mask = mask
        self.edges = {e for i, e in enumerate(TRIPLES13) if mask >> i & 1}
        self.deg = [0]*13
        self.codeg = [[0]*13 for _ in range(13)]
        for e in self.edges:
            for v in e:
                self.deg[v] += 1
            for a, b in combinations(e, 2):
                self.codeg[a][b] += 1
                self.codeg[b][a] += 1
        self.colors = [tuple(sorted((self.codeg[v][w], self.deg[w])
                                   for w in range(13) if w != v)) for v in range(13)]
        self.key = tuple(sorted(self.colors))

    def permutation_to(self, other):
        if self.key != other.key:
            return None
        candidates = [[j for j in range(13) if other.colors[j] == c] for c in self.colors]
        ordered = sorted(range(13), key=lambda i: len(candidates[i]))
        image = [-1]*13

        def assign(k, used):
            if k == 13:
                return tuple(image)
            i = ordered[k]
            prev = ordered[:k]
            for j in candidates[i]:
                if used >> j & 1 or any(self.codeg[i][a] != other.codeg[j][image[a]] for a in prev):
                    continue
                if any((tuple(sorted((a, b, i))) in self.edges) !=
                       (tuple(sorted((image[a], image[b], j))) in other.edges)
                       for a, b in combinations(prev, 2)):
                    continue
                image[i] = j
                found = assign(k+1, used | (1 << j))
                if found is not None:
                    return found
            return None

        return assign(0, 0)


@lru_cache(None)
def classes():
    indexed = defaultdict(list)
    for line in (HERE / "level-13.txt").read_text().splitlines():
        graph = PointGraph(int(line, 16))
        indexed[graph.key].append(graph)
    return indexed


def morphism(mask):
    graph = PointGraph(mask)
    for target in classes()[graph.key]:
        perm = graph.permutation_to(target)
        if perm is not None:
            assert sorted(perm) == list(range(13))
            transformed = sum(1 << IDS13[tuple(sorted(perm[v] for v in e))] for e in graph.edges)
            assert transformed == target.mask
            return {"target": f"{target.mask:x}", "perm": perm}
    raise ValueError(f"Unlisted genuine child: {mask:x}")


def make_formula(mask):
    edges = [t for i, t in enumerate(TRIPLES12) if mask >> i & 1]
    d = 174 - len(edges)
    formula = MissingPairFormula(12)
    for edge in edges:
        formula.clauses.append([formula.pair_ids[p] for p in combinations(edge, 2)])
    xs = list(formula.pair_ids.values())
    formula.at_most(xs, len(xs)-d)
    formula.at_most([-x for x in xs], d)
    for v in range(12):
        deg = sum(v in e for e in edges)
        # The removed vertex was chosen to have minimum degree d.
        formula.at_most([var for pair, var in formula.pair_ids.items() if v in pair], deg+11-d)
    return formula, edges


def verify(mask, temp, archive):
    formula, edges = make_formula(mask)
    occupied = sum(1 << IDS13[e] for e in edges)
    additions = []
    with Solver(name="cadical153", bootstrap_with=formula.clauses) as finder:
        while finder.solve():
            truth = set(finder.get_model())
            missing = [v for v in formula.pair_ids.values() if v in truth]
            child = occupied | sum(1 << IDS13[(*p, 12)] for p, x in formula.pair_ids.items()
                                   if x not in truth)
            assert child.bit_count() == 174
            witness = morphism(child)
            # All admissible links omit exactly the same number of pairs.
            blocking = [-v for v in missing]
            finder.add_clause(blocking)
            formula.clauses.append(blocking)
            additions.append(dict(missing=missing, **witness))
    cnf = formula.as_bytes()
    (temp / "audit.cnf").write_bytes(cnf)
    with Solver(name="cadical153", bootstrap_with=formula.clauses, with_proof=True) as checker:
        if checker.solve():
            raise RuntimeError("Unblocked model")
        proof = ("\n".join(checker.get_proof()) + "\n").encode("ascii")
    (temp / "audit.drat").write_bytes(proof)
    check = subprocess.run([str(RUNTIME / "drat-trim.exe"), "audit.cnf", "audit.drat"], cwd=temp,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check.returncode or b"s VERIFIED" not in check.stdout:
        raise RuntimeError(f"Certificate failed for mask {mask:x}: {check.stdout[-300:]!r}")
    tag = f"{mask:x}"
    archive.writestr(tag + ".drat", proof)
    return dict(mask=tag, links=additions, cnf_sha256=sha256(cnf).hexdigest(),
                proof_sha256=sha256(proof).hexdigest())


def batch(job):
    start, parents, out = job
    name = f"parents-{start:04d}-{start+len(parents):04d}"
    target = out / (name+".zip")
    reports = None
    if target.exists():
        try:
            with ZipFile(target) as archive:
                previous = json.loads(archive.read("witnesses.json"))
                if [int(r["mask"],16) for r in previous] == parents:
                    reports = previous
        except (BadZipFile, KeyError):
            pass
    if reports is None:
        temporary = target.with_suffix(".part")
        with tempfile.TemporaryDirectory() as scratch, ZipFile(temporary, "w",
                compression=ZIP_DEFLATED, compresslevel=1) as archive:
            reports = [verify(mask, Path(scratch), archive) for mask in parents]
            archive.writestr("witnesses.json", json.dumps(reports, separators=(",", ":")))
        temporary.replace(target)
    return len(reports), sum(len(r["links"]) for r in reports), {
        link["target"] for r in reports for link in r["links"]}


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("--workers", type=int, default=3)
    arg.add_argument("--limit", type=int)
    args = arg.parse_args()
    raw = (HERE / "level-12.txt").read_bytes()
    parents = [int(s, 16) for s in raw.splitlines()][:args.limit]
    out = HERE / ("cert-12-13" if args.limit is None else f"cert-12-13-sample-{args.limit}")
    out.mkdir(exist_ok=True)
    total = models = 0
    images = set()
    with ProcessPoolExecutor(args.workers, max_tasks_per_child=1) as executor:
        tasks = [executor.submit(batch, (i, parents[i:i+50], out)) for i in range(0,len(parents),50)]
        for task in as_completed(tasks):
            done, count, targets = task.result()
            total += done
            models += count
            images.update(targets)
            print(f"parents {total}/{len(parents)}, links {models}, classes {len(images)}", flush=True)
    listed = (HERE / "level-13.txt").read_bytes()
    catalogue = set(listed.decode().splitlines())
    if args.limit is None:
        assert images == catalogue
    result = dict(parents=total, links=models, covered=len(images), listed=len(catalogue),
                  input_sha256=sha256(raw).hexdigest(), target_sha256=sha256(listed).hexdigest())
    (out/"manifest.json").write_text(json.dumps(result, indent=2), encoding="utf8")
    print(result, flush=True)


if __name__ == "__main__":
    main()
