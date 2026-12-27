"""E04.  X10 is the only rank-5 sparse paving matroid on ten elements without M(K4) minor that is not strongly base reorderable.

usage: python e04_x10_uniqueness.py PATH_TO_CADICAL PATH_TO_LRAT_CHECK

The formula is second_x10 of check/formulas.py.  First a solution is computed without excluding X10 and found to be isomorphic
to X10.  Then CaDiCaL (2.0 or later) writes an LRAT proof that no further solution exists, and lrat-check, from the drat-trim
distribution, verifies it.  The proof has several gigabytes and is deleted afterwards.
"""

from __future__ import annotations

import subprocess
import sys
import time
from itertools import combinations
from pathlib import Path

from common import WORK, save
from pysat.solvers import Cadical153

from trailcore import Matroid, named
from trailcore.bits import mask

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "check"))
from formulas import second_x10


def main() -> None:
    solver, checker = sys.argv[1:3]
    sets = [mask(c) for c in combinations(range(10), 5)]
    with Cadical153(bootstrap_with=second_x10(exclude=False)) as search:
        assert search.solve()
        true = {v for v in search.get_model() if v > 0}
    assert Matroid(10, [x for i, x in enumerate(sets, 1) if i not in true]).is_isomorphic(named("X10"))
    clauses = second_x10()
    WORK.mkdir(exist_ok=True)
    formula, proof = WORK / "second_x10.cnf", WORK / "second_x10.lrat"
    with formula.open("w", encoding="ascii") as out:
        out.write(f"p cnf {max(abs(v) for c in clauses for v in c)} {len(clauses)}\n")
        out.writelines(" ".join(map(str, c)) + " 0\n" for c in clauses)
    start = time.time()
    command = [solver, "-q", "--lrat", "--no-binary", formula, proof]
    result = subprocess.run(command, capture_output=True, text=True, check=False)
    seconds = round(time.time() - start)
    assert result.returncode == 20, "the solver did not report unsatisfiability"
    size = proof.stat().st_size
    report = subprocess.run([checker, formula, proof], capture_output=True, text=True, check=False).stdout
    assert "VERIFIED" in report and "FAILED" not in report
    proof.unlink()
    formula.unlink()
    print("no second matroid; proof of", size, "bytes verified;", seconds, "s of search")
    save(
        "x10_uniqueness",
        {
            "second_matroid_exists": False,
            "clauses": len(clauses),
            "proof_bytes": size,
            "verified_by": "lrat-check",
            "search_seconds": seconds,
        },
    )


if __name__ == "__main__":
    main()
