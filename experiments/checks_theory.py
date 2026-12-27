"""Computations quoted in the theory that need no search beyond a few minutes.

usage: python checks_theory.py [nonmatroids] [orderability] [separated] [weights] [gadgets] [relations] [critical]
Without arguments all are run.
"""

from __future__ import annotations

import random
import sys
from collections.abc import Iterator
from fractions import Fraction
from itertools import combinations, permutations

from common import save
from pysat.solvers import Cadical153

from trailcore import Gluing, Matroid, NotABlock, NotAMatroid, colour_by_sat, has_minor, is_base_orderable, named, valid_splits
from trailcore.bits import mask, members, pairings
from trailcore.blocks import cube_pairing, empty_pairing, relation_form
from trailcore.catalogue import matroids
from trailcore.cores import trail_core_of_relation
from trailcore.named import CRITICAL
from trailcore.systems import colouring, covered
from trailcore.weights import bin_packing_number, gadget, is_two_type_polymatroid, koenig_weights, profile

# ---- Theorem 2: complexes that are not matroids ----------------------------------------------------------------------


def complexes(n: int) -> Iterator[frozenset[int]]:
    """Down-closed families on n points containing all singletons, one from each isomorphism class."""
    seen = set()
    order = sorted((x for x in range(1 << n) if x.bit_count() >= 2), key=lambda x: (x.bit_count(), x))

    def rec(i: int, family: set[int]) -> Iterator[frozenset[int]]:
        if i == len(order):
            form = min(tuple(sorted(sum(1 << p[e] for e in members(x)) for x in family)) for p in permutations(range(n)))
            if form not in seen:
                seen.add(form)
                yield frozenset(family)
            return
        yield from rec(i + 1, family)
        x = order[i]
        if all(x ^ 1 << e in family for e in members(x)):
            family.add(x)
            yield from rec(i + 1, family)
            family.remove(x)

    yield from rec(0, {0} | {1 << e for e in range(n)})


def colourable(family: frozenset[int], edges: list[tuple[str, str, int]]) -> bool:
    """Two-colourability of a typed graph for a down-closed family, by SAT over the local splits."""
    stars: dict[tuple[int, str], list[int]] = {}
    for i, (u, v, _) in enumerate(edges):
        stars.setdefault((0, u), []).append(i)
        stars.setdefault((1, v), []).append(i)
    clauses = []
    for star in stars.values():
        for k in range(1, len(star) + 1):
            for chosen in combinations(star, k):
                types = [edges[i][2] for i in chosen]
                if len(set(types)) < k or mask(types) not in family:
                    clauses += [[i + 1 for i in chosen], [-i - 1 for i in chosen]]
    with Cadical153(bootstrap_with=clauses) as solver:
        return bool(solver.solve())


def nonmatroids() -> dict[str, object]:
    refuted = 0
    for n in range(3, 6):
        for family in complexes(n):
            triple = next(
                (
                    (z, a, b, c)
                    for z in sorted(family)
                    for a in range(n)
                    for b, c in permutations(range(n), 2)
                    if len({a, b, c}) == 3 and not z & mask((a, b, c))
                    if z | 1 << a in family and z | 1 << b | 1 << c in family
                    if z | 1 << a | 1 << b not in family and z | 1 << a | 1 << c not in family
                ),
                None,
            )
            top = [x for x in family if not any(x | 1 << e in family for e in range(n) if not x >> e & 1)]
            try:
                Matroid(n, top)
                is_matroid = True
            except NotAMatroid:
                is_matroid = False
            assert is_matroid == (triple is None)
            if triple is None:
                continue
            z, a, b, c = triple
            edges = [("L1", "R1", c), ("L3", "R1", a), ("L1", "w", b), ("L3", "w", b)]
            count = 0
            for v, done in (("L1", (c, b)), ("L3", (a, b)), ("R1", (c, a))):
                for t in [x for x in (a, b, c) if x not in done] + 2 * members(z):
                    count += 1
                    edges.append((v, f"r{count}", t) if v[0] == "L" else (f"l{count}", v, t))
            assert not colourable(family, edges)
            refuted += 1
    return {"complexes_that_are_not_matroids": refuted, "refuted": refuted, "vertices": "at most 5"}


# ---- Computation 6.3 ---------------------------------------------------------------------------------------------------


def orderability() -> dict[str, object]:
    total, exceptions = 0, []
    for m in matroids(8, 4):
        try:
            splits = valid_splits(m)
        except NotABlock:
            continue
        if cube_pairing(splits, 8) is None or has_minor(m, named("M(K4)")):
            continue
        total += 1
        if not is_base_orderable(m):
            exceptions.append(m.basis_lists())
    return {"reducible_rank_4_blocks_without_MK4_minor": total, "not_base_orderable": len(exceptions), "bases": exceptions}


# ---- Theorem 9: the rerouting algorithm for separated sparse paving matroids ---------------------------------------------


def separated(trials: int = 4000) -> dict[str, object]:
    """Runs the proof of Theorem 9 as an algorithm on closed gluings with random separated families."""
    rng = random.Random(9)
    reversals = 0
    for _ in range(trials):
        count = rng.randint(1, 5)
        half = [rng.choice([3, 4, 5, 6]) for _ in range(count)]
        ports = [(v, p) for v in range(count) for p in range(2 * half[v])]
        rng.shuffle(ports)
        links = list(zip(ports[::2], ports[1::2], strict=True))
        mate = {a: b for a, b in links} | {b: a for a, b in links}
        # a balanced colouring: alternate along closed trails of an arbitrary pairing at every node
        red = balanced(count, half, mate, rng)
        bad: list[set[int]] = []
        for v in range(count):
            n = 2 * half[v]
            family = {red[v]} if rng.random() < 0.7 else set()
            for _ in range(60):
                x = mask(rng.sample(range(n), half[v]))
                if all((x ^ y).bit_count() >= 10 for y in family):
                    family.add(x)
            bad.append(family)
        while True:
            wrong = [v for v in range(count) if is_bad(red[v], bad[v], half[v])]
            if not wrong:
                break
            before = len(wrong)
            red = improve(red, wrong[0], bad, half, mate, rng)
            reversals += 1
            assert len([v for v in range(count) if is_bad(red[v], bad[v], half[v])]) < before
        for v in range(count):
            assert red[v].bit_count() == half[v]
        assert all((red[v] >> p ^ red[w] >> q) & 1 for (v, p), (w, q) in links)
    return {"runs": trials, "trail_reversals": reversals, "failures": 0}


def is_bad(x: int, family: set[int], r: int) -> bool:
    return x in family or ((1 << 2 * r) - 1) ^ x in family


def balanced(count: int, half: list[int], mate: dict, rng: random.Random) -> list[int]:
    partner = {}
    for v in range(count):
        p = list(range(2 * half[v]))
        rng.shuffle(p)
        for a, b in zip(p[::2], p[1::2], strict=True):
            partner[v, a], partner[v, b] = (v, b), (v, a)
    red = [0] * count
    seen = set()
    for start in mate:
        port, colour = start, 1
        while port not in seen:
            seen.add(port)
            red[port[0]] |= colour << port[1]
            other = partner[port]
            seen.add(other)
            red[other[0]] |= (1 - colour) << other[1]
            port = mate[other]
    return red


def improve(red: list[int], bad_node: int, bad: list[set[int]], half: list[int], mate: dict, rng: random.Random) -> list[int]:
    """One reversal: returns a colouring with fewer bad nodes."""
    step = {}
    forbidden: list[list[int]] = []
    for v, x in enumerate(red):
        r, full = half[v], (1 << 2 * half[v]) - 1
        near = [y for z in bad[v] for y in (z, full ^ z) if y != x and (x ^ y).bit_count() <= 4]
        if is_bad(x, bad[v], r) and v != bad_node:
            near = []
        forbidden.append(near)
        inside, outside = members(x), members(full ^ x)
        while True:
            rng.shuffle(outside)
            image = dict(zip(inside, outside, strict=True))
            if all(mask(image[p] for p in members(x & ~y)) != y & ~x for y in near):
                break
        for p, q in image.items():
            step[v, p] = q
    start = (bad_node, members(red[bad_node])[0])
    while True:
        trail = []
        port = start
        while True:
            q = step[port]
            trail.append((*port, q))
            port = mate[port[0], q]
            if port == start:
                break
        passes: dict[int, list[int]] = {}
        for i, (v, _, _) in enumerate(trail):
            passes.setdefault(v, []).append(i)
        crowded = next((v for v, at in passes.items() if len(at) >= 3), None)
        if crowded is None:
            break
        for i, j in combinations(passes[crowded][:3], 2):
            p1, p2 = (crowded, trail[i][1]), (crowded, trail[j][1])
            step[p1], step[p2] = step[p2], step[p1]
            x = red[crowded]
            ok = all(mask(step[crowded, p] for p in members(x & ~y)) != y & ~x for y in forbidden[crowded])
            if ok:
                break
            step[p1], step[p2] = step[p2], step[p1]
        else:
            raise AssertionError("no permitted exchange of transitions")
    out = list(red)
    for v, p, q in trail:
        out[v] ^= 1 << p ^ 1 << q
    return out


# ---- Theorem 10 --------------------------------------------------------------------------------------------------------


def weights(denominator: int = 40) -> dict[str, object]:
    values = sorted({Fraction(p, q) for q in range(1, denominator + 1) for p in range(1, q + 1)})
    pairs: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {}
    for i, b in enumerate(values):
        if b <= Fraction(1, 9):
            continue
        for a in values[i + 1 :]:
            g = profile(a, b)
            assert koenig_weights([a, b]).koenig == is_two_type_polymatroid(g)
            pairs.setdefault(g, (a, b))
    good = 0
    failed = {2: 0, 3: 0}
    for g, (a, b) in pairs.items():
        if is_two_type_polymatroid(g):
            good += 1
            continue
        for n in (2, 3):
            edges = gadget(a, b, n)
            assert bin_packing_number(edges) == n
            system = frozenset((x, y) for x, top in enumerate(g) for y in range(top + 1))
            typed = [(u, v, int(w == b)) for u, v, w in edges]
            if n == 3 and len(edges) > 150:
                continue
            assert covered(typed, system, n) and colouring(typed, system, n) is None
            assert colouring(typed, system, n + 1) is not None
            failed[n] += 1
    return {
        "profiles": len(pairs),
        "koenig": good,
        "not_koenig": len(pairs) - good,
        "refuted_by_sat": {str(n): k for n, k in failed.items()},
    }


# ---- Theorem 11: gadgets for the hardness proof ---------------------------------------------------------------------------


def gadgets() -> dict[str, object]:
    out: dict[str, object] = {}
    for name, links in (("M(K4)", 1), ("J", 2)):
        m = named(name)
        n = m.ground
        splits = valid_splits(m)
        found = None
        for ends in combinations(range(n), 2 * links):
            for pairing in pairings(2 * links):
                pairs = [(ends[a], ends[b]) for a, b in pairing]
                rest = [e for e in range(n) if e not in ends]
                left = {tuple(x >> e & 1 for e in rest) for x in splits if all((x >> a ^ x >> b) & 1 for a, b in pairs)}
                if len(rest) == 4 and len(left) == 2:
                    found = {"links": pairs, "free": rest, "colourings": sorted(left)}
                    break
            if found:
                break
        assert found is not None
        vectors = sorted(splits)
        affine = all(a ^ b ^ c in splits for a in vectors for b in vectors for c in vectors)
        bijunctive = all((a & b) | (b & c) | (a & c) in splits for a in vectors for b in vectors for c in vectors)
        assert not affine and not bijunctive
        out[name] = {"bit_gadget": found, "affine": affine, "bijunctive": bijunctive}
    return out


# ---- Computation 15.1 -----------------------------------------------------------------------------------------------------


def relations() -> dict[str, object]:
    half = [x for x in range(64) if x.bit_count() == 3 and x & 1]
    classes: dict[bytes, frozenset[int]] = {}
    for choice in range(1, 1 << 10):
        family = frozenset(y for i, x in enumerate(half) if choice >> i & 1 for y in (x, 63 ^ x))
        if cube_pairing(family, 6) is None and empty_pairing(family, 6) is None:
            classes.setdefault(relation_form(family, 6), family)
    assert len(classes) == 1
    (relation,) = classes.values()
    for image in permutations(range(6)):
        gluing = Gluing.copies(relation, 6, 2, [((0, i), (1, image[i])) for i in range(6)])
        if colour_by_sat(gluing) is None:
            return {"classes": 1, "splits": len(relation) // 2, "two_copies_without_colouring": list(image)}
    raise AssertionError("no gluing of two copies without a proper colouring")


# ---- Computation 12.1 -----------------------------------------------------------------------------------------------------


def critical() -> dict[str, object]:
    rows = {}
    for name in CRITICAL:
        rows[name] = "none" if trail_core_of_relation(valid_splits(named(name)), 10) is None else "found"
    assert set(rows.values()) == {"none"}
    assert trail_core_of_relation(valid_splits(named("X10")), 10) is not None
    return {"trail_cores": rows, "control": "X10 found"}


CHECKS = {f.__name__: f for f in (nonmatroids, orderability, separated, weights, gadgets, relations, critical)}


def main() -> None:
    chosen = sys.argv[1:] or list(CHECKS)
    for name in chosen:
        record = CHECKS[name]()
        save(f"check_{name}", record)
        print(name, {k: v for k, v in record.items() if k != "bases"}, flush=True)


if __name__ == "__main__":
    main()
