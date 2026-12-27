"""E06.  Rank-5 blocks on ten elements without M(K4) and J minors that have a universally invalid pairing.

The formula check/formulas.py, fifth_failure, describes such matroids with the pairing {0,1}, ..., {8,9}, one or a few from each
isomorphism class.  Here all its solutions are enumerated without excluding F1-F4, which shows that the formula finds the known
matroids.  That there is no other one is proved by data/proofs/fifth_failure.lrat.xz (check/verify_unsat.py).

Such a matroid that is connected is an excluded minor for the Koenig property: it fails by Theorem 5, and its proper block minors
have rank at most four and no minor M(K4) or J, so they are reducible by Theorem 6.
"""

from __future__ import annotations

import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

from common import save
from pysat.solvers import Cadical153

from trailcore import Matroid, is_base_orderable, named
from trailcore.bits import mask
from trailcore.blocks import cube_pairing, empty_pairing, valid_splits

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "check"))
from formulas import fifth_failure


def main() -> None:
    sets = [mask(c) for c in combinations(range(10), 5)]
    known = {named(f"F{i}").canonical_form(): f"F{i}" for i in range(1, 5)}
    found: Counter[str] = Counter()
    with Cadical153(bootstrap_with=fifth_failure(exclude=False)) as solver:
        while solver.solve():
            true = {v for v in solver.get_model() if v > 0}
            m = Matroid(10, [x for i, x in enumerate(sets, 1) if i in true])
            splits = valid_splits(m)
            assert cube_pairing(splits, 10) is None and empty_pairing(splits, 10) is not None
            assert m.is_connected() and not is_base_orderable(m)
            found[known.get(m.canonical_form(), "new")] += 1
            solver.add_clause([-i if i in true else i for i in range(1, len(sets) + 1)])
    assert set(found) == {"F1", "F2", "F3", "F4"}
    print("all solutions, by isomorphism class:", dict(sorted(found.items())))
    save("rank5_failures", {"solutions_by_class": found, "complete": True, "proof": "data/proofs/fifth_failure.lrat.xz"})


if __name__ == "__main__":
    main()
