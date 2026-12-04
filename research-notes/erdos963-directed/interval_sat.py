"""Exact SAT separation for dissociated-subset-free positive integer sets.

The cardinality variables select numbers in the stated ambient universe. Each
added negative clause is the complete vertex set of one dissociated hyperedge.
An UNSAT answer thus certifies the bounded exclusion even if only some
hyperedges were added; a SAT answer is checked by full combination traversal.
"""
import argparse
from array import array
import hashlib
import json
from pathlib import Path
import random
import sys
import tempfile
import time

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def stable_at_all_positive_starts(edge):
    offsets = sorted(v-1 for v in edge)
    return all(sum(offsets[-j:]) <= sum(offsets[:j+1]) for j in range(1,(len(edge)+1)//2))


def dissociated_edges(pool, size, robust=False):
    chosen = []
    def visit(first, sums):
        need = size - len(chosen)
        if need == 1:
            for i in range(first, len(pool)):
                v = pool[i]
                if not sums & (sums << v):
                    edge = [*chosen, v]
                    if not robust or stable_at_all_positive_starts(edge):
                        yield edge
            return
        for i in range(first, len(pool) - need + 1):
            v = pool[i]
            added = sums << v
            if added & sums:
                continue
            chosen.append(v)
            yield from visit(i + 1, sums | added)
            chosen.pop()
    yield from visit(0, 1)


def solve(N, size, target, seed, solver_name, save, start, robust):
    numbers = list(range(start, start + N))
    ids = {v : i+1 for i, v in enumerate(numbers)}
    card = CardEnc.atleast(lits=list(ids.values()), bound=target, encoding=EncType.seqcounter)
    tag="translate" if robust else "interval"
    filename = Path(__file__).parent / f"{tag}-{start}-{start+N-1}-k{size}-t{target}-{solver_name}"
    negative = array('H')
    hasher = hashlib.sha256()
    rng = random.Random(seed)
    stats = {"start": start, "end": numbers[-1], "k": size, "target": target,
             "solver": solver_name, "seed": seed, "stable_at_every_positive_start":robust}
    begin = time.monotonic()
    with Solver(name=solver_name, bootstrap_with=card.clauses) as solver:
        # First supply constraints from the densely occupied lower endpoint.
        for edge in dissociated_edges(numbers[:min(N, target+4)], size, robust):
            solver.add_clause([-ids[v] for v in edge])
            negative.extend(edge)
        rounds = 0
        while solver.solve():
            rounds += 1
            selected = sorted(numbers[v-1] for v in solver.get_model() if 0 < v <= N)
            # Edges violating this solution cannot already have been supplied.
            rng.shuffle(selected)
            batch = 0
            for edge in dissociated_edges(selected, size, robust):
                solver.add_clause([-ids[v] for v in edge])
                negative.extend(edge)
                batch += 1
                if batch >= 2400:
                    break
            if not batch:
                stats["witness"] = sorted(selected)
                break
            if rounds % 100 == 0:
                print("progress", rounds, len(negative)//size, round(time.monotonic()-begin,1), flush=True)
        stats["sat"] = "witness" in stats
        stats["rounds"] = rounds
        stats["edges"] = len(negative)//size
        stats["solver_stats"] = solver.accum_stats()
    data = negative.tobytes()
    stats["edge_sha256"] = hashlib.sha256(data).hexdigest()
    stats["elapsed"] = time.monotonic()-begin
    if save:
        filename.with_suffix(".u16").write_bytes(data)
    filename.with_suffix(".json").write_text(json.dumps(stats,indent=2)+"\n", encoding="utf8")
    print(json.dumps(stats), flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("N", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("target", type=int)
    parser.add_argument("--start", default=1, type=int)
    parser.add_argument("--seed", default=51, type=int)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--robust",action="store_true")
    opt=parser.parse_args()
    solve(opt.N, opt.k, opt.target, opt.seed, opt.solver, opt.save, opt.start, opt.robust)
