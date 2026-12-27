"""E08.  Is every trail core the basis family of an identically self-dual matroid?

For given r the conditions (closure under complement, Hall's condition, shortcut-free sequences) are encoded over all
complementary pairs of r-subsets of a 2r-set, together with one violated instance of basis exchange: members A, B and p in A - B
such that no A - p + q with q in B - A is a member.  Up to symmetry the instance depends only on |A - B|.  For |A - B| = 1 and
|A - B| = r a violation contradicts the definition, so 2 <= |A - B| <= r - 1.  Unsatisfiability of all instances proves the
statement for this r.  Sequences of length at least three are added when a candidate violates them.
"""

from __future__ import annotations

import argparse
import time
from itertools import combinations, permutations

from common import save
from pysat.solvers import Cadical153

from trailcore.bits import mask, members
from trailcore.cores import is_self_dual_family, verify_core


def decide(r: int, distance: int, seconds: float) -> tuple[str, frozenset[int] | None, int]:
    n, full = 2 * r, (1 << 2 * r) - 1
    everything = [mask(c) for c in combinations(range(n), r)]
    index = {}
    for x in everything:
        if x & 1:
            index[x] = index[full ^ x] = len(index) // 2 + 1
    start = time.time()
    with Cadical153() as solver:
        for x in everything:
            inside, outside = members(x), members(full ^ x)
            for k in range(1, r + 1):
                for ps in combinations(inside, k):
                    for qs in combinations(outside, r + 1 - k):
                        solver.add_clause([-index[x], *(index[x ^ 1 << p ^ 1 << q] for p in ps for q in qs)])
            for p1, p2 in permutations(inside, 2):
                for q1, q2 in permutations(outside, 2):
                    first, second = x ^ 1 << p1 ^ 1 << q1, x ^ 1 << p2 ^ 1 << q2
                    clause = {-index[x], -index[first], -index[second], index[x ^ 1 << p1 ^ 1 << q2]}
                    clause.add(index[first ^ 1 << p2 ^ 1 << q2])
                    if not any(-v in clause for v in clause):
                        solver.add_clause(sorted(clause))
        a, b = mask(range(r)), mask(range(distance, distance + r))
        solver.add_clause([index[a]])
        solver.add_clause([index[b]])
        for q in range(r, r + distance):
            solver.add_clause([-index[a ^ 1 | 1 << q]])
        added = 0
        while time.time() - start < seconds:
            if not solver.solve():
                return "none", None, added
            true = {v for v in solver.get_model() if v > 0}
            family = frozenset(x for x in everything if index[x] in true)
            violated = violations(family, everything, r)
            if not violated:
                return "exists", family, added
            for clause in violated:
                solver.add_clause([index[x] if s else -index[x] for x, s in clause])
                added += 1
    return "undecided", None, added


def violations(family: frozenset[int], everything: list[int], r: int) -> list[list[tuple[int, bool]]]:
    """One violated clause at every member with a shortcut-free sequence that leaves the family."""
    full, out = (1 << 2 * r) - 1, []
    for x in family:
        arcs = {p: [q for q in members(full ^ x) if x ^ 1 << p ^ 1 << q in family] for p in members(x)}
        stack: list[tuple[tuple[tuple[int, int], ...], int]] = [((), x)]
        while stack:
            seq, y = stack.pop()
            if len(seq) >= 3 and y not in family:
                clause = {(x, False), (y, True)}
                for i, (p, q) in enumerate(seq):
                    clause.add((x ^ 1 << p ^ 1 << q, False))
                    clause.update((x ^ 1 << p ^ 1 << later, True) for _, later in seq[i + 1 :])
                out.append(sorted(clause))
                break
            for p, qs in arcs.items():
                if all(p != a for a, _ in seq):
                    for q in qs:
                        if all(q != b and q not in arcs[a] for a, b in seq):
                            stack.append(((*seq, (p, q)), y ^ 1 << p ^ 1 << q))
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, default=4)
    parser.add_argument("--seconds", type=float, default=600)
    args = parser.parse_args()
    rows = []
    for distance in range(2, args.rank):
        answer, family, added = decide(args.rank, distance, args.seconds)
        row = {"rank": args.rank, "distance": distance, "core_with_violated_exchange": answer, "added_clauses": added}
        if family is not None:
            everything = [mask(c) for c in combinations(range(2 * args.rank), args.rank)]
            assert verify_core(everything, family, args.rank).is_core and not is_self_dual_family(family, 2 * args.rank)
            row["core"] = sorted(members(x) for x in family)
        rows.append(row)
        print({k: v for k, v in row.items() if k != "core"}, flush=True)
    save(f"cores_are_matroids_rank{args.rank}", {"rows": rows})


if __name__ == "__main__":
    main()
