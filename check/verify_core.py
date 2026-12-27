"""Checker for self-dual trail cores and for the irreducibility of the block that contains them.  Standard library only.

A certificate lists a matroid N of rank r on 2r elements (bases) and a family C of r-subsets.  Checked:
  1. basis exchange for N and for C, closure of C under complement, and C contained in the valid splits of N
     (so C is the basis family of an identically self-dual matroid, and N contains a trail core);
  2. Hall's condition and all shortcut-free sequences for C, directly from the definition of a trail core;
  3. every pairing of the ground set has a transversal that is not a valid split (N is not strongly base reorderable);
  4. every proper block minor of N has a pairing all of whose transversals are valid splits.
For the matroid X10 the circuit-hyperplanes are also compared with the planes of AG(3,2).

usage: python verify_core.py FILE [FILE ...]
"""

import json
import sys
from itertools import combinations


def is_matroid(bases):
    return all(any((a - {x}) | {y} in bases for y in b - a) for a in bases for b in bases for x in a - b)


def pairings(items):
    if not items:
        yield ()
        return
    for i in range(1, len(items)):
        for rest in pairings(items[1:i] + items[i + 1 :]):
            yield ((items[0], items[i]), *rest)


def transversals(pairing):
    out = [frozenset()]
    for a, b in pairing:
        out = [t | {a} for t in out] + [t | {b} for t in out]
    return out


def reducible(ground, splits):
    return any(all(t in splits for t in transversals(p)) for p in pairings(sorted(ground)))


def check_core(core, ground, r):
    sequences = 0
    for x in core:
        arcs = {p: {q for q in ground - x if (x - {p}) | {q} in core} for p in x}
        for k in range(1, r + 1):
            for chosen in combinations(sorted(x), k):
                assert len(set().union(*(arcs[p] for p in chosen))) >= k, "Hall's condition fails"
        stack = [((), ())]
        while stack:
            ps, qs = stack.pop()
            if len(ps) >= 2:
                sequences += 1
                assert (x - set(ps)) | set(qs) in core, "a shortcut-free sequence leaves the core"
            for p in x - set(ps):
                for q in arcs[p] - set(qs):
                    if all(q not in arcs[s] for s in ps):
                        stack.append(((*ps, p), (*qs, q)))
    return sequences


def check_x10(bases, ground):
    circuits = {frozenset(c) for c in combinations(sorted(ground), 5)} - bases
    planes = {frozenset(c) for c in combinations(range(8), 4) if c[0] ^ c[1] ^ c[2] ^ c[3] == 0}
    faces = {f for f in planes if any(len({v >> i & 1 for v in f}) == 1 for i in range(3))}
    assert len(planes) == 14 and len(faces) == 6
    assert circuits == {f | {8} for f in faces} | {f | {9} for f in planes - faces}, "not the matroid X10"


def main(path):
    with open(path, encoding="utf-8") as handle:
        data = json.load(handle)
    ground, r = frozenset(range(data["ground_set"])), data["rank"]
    bases = {frozenset(b) for b in data["bases"]}
    core = {frozenset(b) for b in data["core_bases"]}
    assert len(ground) == 2 * r and bases and all(len(b) == r for b in bases) and is_matroid(bases), "not a matroid"
    splits = {b for b in bases if ground - b in bases}
    assert core and core <= splits and all(ground - x in core for x in core), (
        "C is not a complement-closed family of valid splits"
    )
    if data["kind"] == "self-dual":
        assert is_matroid(core), "C is not the basis family of a matroid"
    if data.get("object") == "X10":
        check_x10(bases, ground)
    sequences = check_core(core, ground, r)
    assert not reducible(ground, splits), "the block has a universally valid pairing"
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
                    assert reducible(rest, local), ("irreducible proper block minor", z, d)
    print(
        f"{data.get('object', path)}: {len(bases)} bases, core with {len(core) // 2} complementary pairs, {sequences} sequences;",
        f"irreducible, {minors} proper block minors reducible. CERTIFICATE VERIFIED",
    )


if __name__ == "__main__":
    for name in sys.argv[1:]:
        main(name)
