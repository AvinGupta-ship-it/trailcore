"""E08.  Trail cores of rank at most three, by enumeration of all complement-closed families.

For ranks 3 to 6 the statement "every trail core is the family of bases of an identically self-dual matroid" is proved by the
files core_exchange_*.lrat.xz in data/proofs (check/verify_unsat.py).
"""

from __future__ import annotations

from common import save

from trailcore.cores import is_self_dual_family, verify_core


def main() -> None:
    record = {}
    for r in (2, 3):
        n = 2 * r
        full = (1 << n) - 1
        half = [x for x in range(1 << n) if x.bit_count() == r and x & 1]
        everything = frozenset(half) | {full ^ x for x in half}
        cores = 0
        for choice in range(1, 1 << len(half)):
            chosen = [x for i, x in enumerate(half) if choice >> i & 1]
            family = frozenset(chosen) | {full ^ x for x in chosen}
            is_core = verify_core(everything, family, r).is_core
            assert is_core == is_self_dual_family(family, n)
            cores += is_core
        record[f"rank {r}"] = {"families": (1 << len(half)) - 1, "trail_cores": cores}
    print(record)
    save("cores_are_matroids", record)


if __name__ == "__main__":
    main()
