"""Replay the archived certificates for the two top deletion layers.

Only the Python standard library is needed for checking the witnesses and
archive hashes. Pass --checker PATH/TO/drat-trim to replay all DRAT proofs.
No SAT solver or graph-isomorphism package is used.
"""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent


def check(test, reason):
    if not test:
        raise ValueError(reason)


def edges_at(mask, n):
    triples = list(combinations(range(n), 3))
    check(0 <= mask < 1 << len(triples), "out-of-range graph mask")
    return {triple for j, triple in enumerate(triples) if mask >> j & 1}


def distinct_classes(masks, n):
    triples = tuple(combinations(range(n), 3))

    def point_colors(mask):
        old = edges_at(mask,n)
        degrees = Counter(v for e in old for v in e)
        co = Counter(pair for e in old for pair in combinations(e,2))
        colors = [tuple(sorted((co[tuple(sorted((u,v)))],degrees[v])
                        for v in range(n) if v != u)) for u in range(n)]
        return old,co,colors

    buckets = defaultdict(list)
    for mask in masks:
        _,_,colors = point_colors(mask)
        key = bytes(value for color in sorted(colors) for pair in color for value in pair)
        buckets[key].append(mask)
    for group in buckets.values():
        if len(group) == 1:
            continue
        triple_keys = set()
        for mask in group:
            old,co,colors = point_colors(mask)
            ranks = {color:i for i,color in enumerate(sorted(set(colors)))}
            profile = Counter((t in old,tuple(sorted(
                (ranks[colors[u]],co[tuple(x for x in t if x != u)]) for u in t)))
                for t in triples)
            sig = tuple(sorted(profile.items()))
            check(sig not in triple_keys, "invariants do not separate these classes")
            triple_keys.add(sig)


def clauses_for(n, old, vertex_degree, banned):
    pairs = list(combinations(range(n), 2))
    ids = {p: i+1 for i, p in enumerate(pairs)}
    nv = len(pairs)
    rows = [[ids[p] for p in combinations(t, 2)] for t in sorted(old)]

    def bound(lits, limit):
        nonlocal nv
        if limit < 0:
            rows.append([])
        elif limit < len(lits):
            counts = []
            for i, literal in enumerate(lits, 1):
                nxt = list(range(nv+1, nv+1+min(i, limit+1)))
                nv = nxt[-1]
                rows.append([-literal, nxt[0]])
                for k, flag in enumerate(counts):
                    rows.append([-flag, nxt[k]])
                    if k+1 < len(nxt):
                        rows.append([-literal, -flag, nxt[k+1]])
                counts = nxt
            rows.append([-counts[-1]])

    bound(list(ids.values()), len(pairs)-vertex_degree)
    if n == 12:
        bound([-v for v in ids.values()], vertex_degree)
    for v in range(n):
        degree = sum(v in e for e in old)
        bound([ids[p] for p in pairs if v in p], degree+n-1-vertex_degree)
    rows.extend([[-literal for literal in assignment] for assignment in banned])
    lines = [f"p cnf {nv} {len(rows)}"] + [" ".join(map(str,r))+" 0" for r in rows]
    return ("\n".join(lines)+"\n").encode("ascii")


def check_proof(raw, proof, record, scratch, checker):
    check(sha256(raw).hexdigest() == record["cnf_sha256"], "CNF checksum")
    check(sha256(proof).hexdigest() == record["proof_sha256"], "proof checksum")
    if checker:
        cnf = scratch / "check.cnf"
        drat = scratch / "check.drat"
        cnf.write_bytes(raw)
        drat.write_bytes(proof)
        run = subprocess.run([checker, str(cnf), str(drat)], capture_output=True)
        check(run.returncode == 0 and b"s VERIFIED" in run.stdout, "invalid DRAT")


def bounded_layers(scratch, checker):
    parents = {int(i,16) for i in (HERE/"level-12.txt").read_text().splitlines()}
    children = {int(i,16) for i in (HERE/"level-13.txt").read_text().splitlines()}
    distinct_classes(parents,12)
    distinct_classes(children,13)
    spectra = {mask: edges_at(mask,13) for mask in children}
    pairs = list(combinations(range(12), 2))
    observed = set()
    images = Counter()
    for path in sorted((HERE/"cert-12-13").glob("*.zip")):
        with ZipFile(path) as z:
            for row in json.loads(z.read("witnesses.json")):
                tag = row["mask"]
                mask = int(tag, 16)
                check(mask in parents and mask not in observed, "duplicate/unlisted parent")
                observed.add(mask)
                old = edges_at(mask, 12)
                d = 174-len(old)
                assignments = []
                for witness in row["links"]:
                    missing = tuple(witness["missing"])
                    check(len(missing) == len(pairs)-d and list(missing)==sorted(set(missing))
                          and all(1 <= v <= len(pairs) for v in missing), "invalid omissions")
                    check(missing not in assignments, "duplicate assignment")
                    assignments.append(missing)
                    ext = old | {(*p,12) for i,p in enumerate(pairs,1) if i not in missing}
                    check(min(sum(v in e for e in ext) for v in range(13))==d, "minimum degree")
                    target = int(witness["target"],16)
                    perm = witness["perm"]
                    check(sorted(perm)==list(range(13)), "nonbijective permutation")
                    moved = {tuple(sorted(perm[v] for v in e)) for e in ext}
                    check(spectra.get(target)==moved, "invalid isomorphism")
                    images[target] += 1
                cnf = clauses_for(12,old,d,assignments)
                check_proof(cnf,z.read(tag+".drat"),row,scratch,checker)
    check(observed == parents and images.keys() == children, "coverage")

    directory = HERE/"cert-13-14"
    seen = set()
    report = json.loads((directory/"manifest.json").read_bytes())
    for row in report["records"]:
        mask = int(row["mask"],16)
        check(mask in children and mask not in seen, "wrong parent on final layer")
        seen.add(mask)
        prefix = directory/row["file_prefix"]
        old = spectra[mask]
        check(len(old)==174 and all(not all(t in old for t in combinations(q,3))
              for q in combinations(range(13),4)), "invalid 13-vertex input")
        cnf = clauses_for(13,old,47,[])
        check(prefix.with_suffix(".cnf").read_bytes()==cnf, "archived CNF mismatch")
        check_proof(cnf,prefix.with_suffix(".drat").read_bytes(),row,scratch,checker)
    check(seen==children, "incomplete final layer")
    print(json.dumps(dict(parents=len(observed), witnessed_links=images.total(),
                          target_classes=len(images), final_refutations=len(seen),
                          drat_replayed=bool(checker))))


if __name__ == "__main__":
    opts = argparse.ArgumentParser()
    opts.add_argument("--checker", type=Path)
    args = opts.parse_args()
    with TemporaryDirectory() as temp:
        bounded_layers(Path(temp),args.checker.resolve() if args.checker else None)
