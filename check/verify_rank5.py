"""Checker for the matroids F1-F4, B1-B11 and the four matroids of Proposition 4.7.  Standard library only.

For every case: basis exchange; the stated base-orderability; no universally valid pairing; every proper block minor has one
(so the matroid is an excluded minor for strong base reorderability).  For F1-F4 the stated pairing is universally invalid and
the matroid is connected (so it is an excluded minor for the Koenig property).  For B1-B11 no pairing is universally invalid.
For the matroids of Proposition 4.7: basis exchange; the stated base-orderability; the bases are closed under complement; no
pairing is universally valid or universally invalid.  Nothing is stated about their minors.

usage: python verify_rank5.py FILE
"""

import json
import sys
from functools import cache
from itertools import combinations


@cache
def cubes(k):
    """Transversals of all pairings of range(k)."""

    def pairings(items):
        if not items:
            yield ()
            return
        for i in range(1, len(items)):
            for rest in pairings(items[1:i] + items[i + 1 :]):
                yield ((items[0], items[i]), *rest)

    out = []
    for pairing in pairings(tuple(range(k))):
        sets = [frozenset()]
        for a, b in pairing:
            sets = [t | {a} for t in sets] + [t | {b} for t in sets]
        out.append(sets)
    return out


def reducible(ground, splits):
    position = {x: i for i, x in enumerate(sorted(ground))}
    local = {frozenset(position[x] for x in s) for s in splits}
    return any(all(t in local for t in cube) for cube in cubes(len(position)))


def base_orderable(bases):
    def perfect(a, b):
        match = {}

        def augment(x, seen):
            for y in b - a:
                if y not in seen and (a - {x}) | {y} in bases and (b - {y}) | {x} in bases:
                    seen.add(y)
                    if y not in match or augment(match[y], seen):
                        match[y] = x
                        return True
            return False

        return all(augment(x, set()) for x in a - b)

    return all(perfect(a, b) for a in bases for b in bases)


def main(path):
    with open(path, encoding="utf-8") as handle:
        cases = json.load(handle)
    for name, case in cases.items():
        if "nonbases" not in case:
            continue
        ground, r = frozenset(range(case["ground_set"])), case["rank"]
        missing = {frozenset(b) for b in case["nonbases"]}
        bases = {frozenset(c) for c in combinations(sorted(ground), r)} - missing
        for a in bases:
            for b in bases:
                for x in a - b:
                    assert any((a - {x}) | {y} in bases for y in b - a), (name, "basis exchange fails")
        assert base_orderable(bases) == case["base_orderable"], (name, "base-orderability is wrong")
        splits = {b for b in bases if ground - b in bases}
        assert splits and not reducible(ground, splits), (name, "a universally valid pairing exists")
        if "invalid_pairing" in case:
            pairs = [tuple(p) for p in case["invalid_pairing"]]
            assert sorted(e for p in pairs for e in p) == sorted(ground)
            sets = [frozenset()]
            for a, b in pairs:
                sets = [t | {a} for t in sets] + [t | {b} for t in sets]
            assert not any(t in splits for t in sets), (name, "a transversal is a valid split")

            def rank(x, bases=bases):
                return max(len(b & x) for b in bases)

            for k in range(1, r + 1):
                for c in map(frozenset, combinations(sorted(ground), k)):
                    assert rank(c) + rank(ground - c) > r, (name, "the matroid is not connected")
        else:
            assert all(any(t in splits for t in cube) for cube in cubes(2 * r)), (
                name,
                "a universally invalid pairing exists",
            )
        if case.get("identically_self_dual"):
            assert splits == bases, (name, "a complement of a basis is not a basis")
            print(f"{name}: {len(bases)} bases, identically self-dual, no universally valid pairing", flush=True)
            continue
        minors = 0
        for k in range(1, r):
            for z in combinations(sorted(ground), k):
                for d in combinations(sorted(ground - set(z)), k):
                    rest = ground - set(z) - set(d)
                    local = {
                        s
                        for s in map(frozenset, combinations(sorted(rest), r - k))
                        if s | set(z) in bases and (rest - s) | set(z) in bases
                    }
                    if local:
                        minors += 1
                        assert reducible(rest, local), (name, "irreducible proper block minor", z, d)
        kind = "base-orderable" if case["base_orderable"] else "not base-orderable"
        pairing = "universally invalid pairing, connected" if "invalid_pairing" in case else "no universally invalid pairing"
        print(
            f"{name}: {len(bases)} bases, {len(splits) // 2} pairs of valid splits, {kind}, irreducible, {pairing},",
            f"{minors} proper block minors reducible",
            flush=True,
        )
    print("ALL CASES VERIFIED")


if __name__ == "__main__":
    main(sys.argv[1])
