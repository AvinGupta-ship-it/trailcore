"""E04.  X10 is the only rank-5 sparse paving matroid on ten elements without M(K4) minor that is not strongly base reorderable.

usage: python e04_x10_uniqueness.py [PATH_TO_CADICAL PATH_TO_LRAT_CHECK]

Such a matroid has no universally valid pairing, so each of the 945 pairings has a transversal in the set H of
circuit-hyperplanes.  A 5-set is a transversal of 120 pairings, hence H has at least eight members.  The exhaustive search
native/sparse_paving.cpp is run

* with one given member of H, under the assumption that no two members of H have three common elements, and
* with three given members, the first two of which have three common elements, for every such triple up to symmetry.

All families found are isomorphic to the set of circuit-hyperplanes of X10, and none of them can be enlarged.

If the paths of CaDiCaL (2.0 or later) and of lrat-check, from the drat-trim distribution, are given, the statement is proved a
second time: the formula second_x10 of check/formulas.py describes a second matroid, CaDiCaL refutes it, and lrat-check
verifies the refutation.  It has several gigabytes and is deleted afterwards.
"""

from __future__ import annotations

import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, permutations
from pathlib import Path

from common import WORK, kernel, run, save

from trailcore import Matroid, named
from trailcore.bits import mask

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "check"))
from formulas import second_x10

SETS = [mask(c) for c in combinations(range(10), 5)]


def form(family: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    """Canonical form of a sequence of subsets of {0,...,9}: the types of the points, for the best order of the sets."""
    return min(tuple(sorted(tuple(x >> e & 1 for x in order) for e in range(10))) for order in permutations(family))


def starts() -> list[tuple[int, ...]]:
    """Triples of 5-sets with pairwise at most three common elements, the first two with three, up to symmetry."""
    first, second = 0b0000011111, 0b0001100111
    found: dict[tuple[tuple[int, ...], ...], tuple[int, ...]] = {}
    for third in SETS:
        if all((third ^ x).bit_count() >= 4 for x in (first, second)):
            found.setdefault(form((first, second, third)), (first, second, third))
    return list(found.values())


def search() -> dict[str, object]:
    WORK.mkdir(exist_ok=True)
    kernel("sparse_paving")  # compile before the parallel runs
    jobs = [(6, SETS[0]), *((4, *start) for start in starts())]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        outputs = list(pool.map(lambda job: run("sparse_paving", *job), jobs))
    expected = named("X10").canonical_form()
    nodes, families = 0, set()
    for output in outputs:
        *rows, last = output.splitlines()
        nodes += int(last.split()[1])
        for row in rows:
            members, available = row.split(":")
            assert int(available) == 0
            families.add(frozenset(map(int, members.split())))
    for family in families:
        assert Matroid(10, [x for x in SETS if x not in family]).canonical_form() == expected
    print("starting configurations", len(jobs), "nodes", nodes, "families", len(families), "all isomorphic to X10")
    return {"starting_configurations": len(jobs), "nodes": nodes, "families_found": len(families), "all_isomorphic_to_X10": True}


def refute(solver: str, checker: str) -> dict[str, object]:
    clauses = second_x10()
    formula, proof = WORK / "second_x10.cnf", WORK / "second_x10.lrat"
    with formula.open("w", encoding="ascii") as out:
        out.write(f"p cnf {max(abs(v) for c in clauses for v in c)} {len(clauses)}\n")
        out.writelines(" ".join(map(str, c)) + " 0\n" for c in clauses)
    start = time.time()
    result = subprocess.run([solver, "-q", "--lrat", "--no-binary", formula, proof], capture_output=True, text=True, check=False)
    seconds = round(time.time() - start)
    assert result.returncode == 20, "the solver did not report unsatisfiability"
    size = proof.stat().st_size
    report = subprocess.run([checker, formula, proof], capture_output=True, text=True, check=False).stdout
    assert "VERIFIED" in report and "FAILED" not in report
    proof.unlink()
    formula.unlink()
    print("no second matroid; proof of", size, "bytes verified;", seconds, "s of search")
    return {"clauses": len(clauses), "proof_bytes": size, "verified_by": "lrat-check"}


def main() -> None:
    record: dict[str, object] = {"search": search()}
    if len(sys.argv) > 2:
        record["refutation"] = refute(*sys.argv[1:3])
    save("x10_uniqueness", record)


if __name__ == "__main__":
    main()
