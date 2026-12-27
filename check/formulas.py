"""Propositional formulas behind the nonexistence statements.  Python standard library only.

Every function returns a list of clauses (lists of nonzero integers) in a fixed order.  Each docstring says why the formula is
satisfiable if a counterexample to the statement exists.  Sets are bitmasks; elements are 0, 1, 2, ...

Symmetry.  If a set of assignments is mapped to itself by a group of permutations of the variables V(x), it contains, with
every assignment, the lexicographically least one of its orbit for a fixed order of the variables.  So the constraints "the
assignment is at most its image under g, compared on the first L variables that g moves" can be added for all g in the group at
once.
"""

import json
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

NAMED = Path(__file__).resolve().parent.parent / "src" / "trailcore" / "data" / "named.json"


def mask(elements):
    out = 0
    for e in elements:
        out |= 1 << e
    return out


@cache
def members(x):
    return tuple(e for e in range(x.bit_length()) if x >> e & 1)


def move(x, p):
    return mask(p[e] for e in members(x))


def pairings(items):
    if not items:
        yield ()
        return
    for i in range(1, len(items)):
        for rest in pairings(items[1:i] + items[i + 1 :]):
            yield ((items[0], items[i]), *rest)


def transversals(pairing):
    out = [0]
    for a, b in pairing:
        out = [x | 1 << e for x in out for e in (a, b)]
    return out


def named(name):
    """Bases of a matroid of the data file as a set of bitmasks."""
    entry = json.loads(NAMED.read_text(encoding="utf-8"))[name]
    if "bases" in entry:
        return {mask(b) for b in entry["bases"]}
    missing = {mask(b) for b in entry.get("nonbases", entry.get("circuit_hyperplanes", []))}
    return {x for x in map(mask, combinations(range(entry["ground_set"]), entry["rank"])) if x not in missing}


def exchange_clauses(sets, var):
    """Basis exchange: for bases A, B and p in A - B some A - p + q with q in B - A is a basis."""
    out = []
    for a in sets:
        for b in sets:
            if (a & ~b).bit_count() > 1:
                for p in members(a & ~b):
                    out.append([-var[a], -var[b], *(var[a ^ 1 << p ^ 1 << q] for q in members(b & ~a))])
    return out


def lex_clauses(order, var, p, length, top):
    """The assignment is lexicographically at most its image under p on the first `length` moved positions."""
    out, equal, count = [], None, 0
    for x in order:
        y = move(x, p)
        if y == x:
            continue
        a, b = var[x], var[y]
        before = [-equal] if equal else []
        out.append([*before, -a, b])  # equal so far implies a <= b
        count += 1
        if count == length:
            break
        top += 1  # the new variable is implied by "equal so far and a = b"
        out += [[*before, b, top], [*before, -a, top]]
        equal = top
    return out, top


def is_lex_least(family, order, group, length):
    """Whether the indicator vector of a family satisfies the constraints of lex_clauses for the whole group."""
    for p in group:
        count = 0
        for x in order:
            y = move(x, p)
            if y == x:
                continue
            a, b = x in family, y in family
            if a != b:
                if a:
                    return False
                break
            count += 1
            if count == length:
                break
    return True


def fifth_failure(length=40, exclude=True):
    """A fifth rank-5 matroid on ten elements with a valid split, no M(K4) or J minor and a universally invalid pairing.

    The pairing can be moved to {0,1}, ..., {8,9}.  Variables: V(x) for the 252 five-element sets ("x is a basis"), W(x) for the
    126 complementary pairs ("x and its complement are bases").  The symmetries are the 3840 permutations preserving the
    pairing.  The matroids F1-F4 are excluded; with exclude=False they are solutions.
    """
    n, full = 10, 1023
    sets = [mask(c) for c in combinations(range(n), 5)]
    var = {x: i + 1 for i, x in enumerate(sets)}
    clauses = exchange_clauses(sets, var)
    pairing = tuple((2 * i, 2 * i + 1) for i in range(5))
    crossing = transversals(pairing)
    clauses += [[-var[x], -var[full ^ x]] for x in crossing if x & 1]
    top, some = len(sets), []
    for x in sets:
        if x & 1:
            top += 1
            some.append(top)
            clauses += [[-top, var[x]], [-top, var[full ^ x]]]
    clauses.append(some)
    k4 = {mask(c) for c in combinations(range(6), 3)} - {0b001011, 0b010101, 0b100110, 0b111000}  # edges 01 02 03 12 13 23
    for bases, m, r in ((k4, 6, 3), (named("J"), 8, 4)):
        copies = sorted({tuple(sorted(move(b, p) for b in bases)) for p in permutations(range(m))})
        subsets = [mask(c) for c in combinations(range(m), r)]
        for z in combinations(range(n), 5 - r):
            for ground in combinations([e for e in range(n) if e not in z], m):
                place = {x: var[mask(z) | mask(ground[i] for i in members(x))] for x in subsets}
                clauses += [[-place[x] if x in copy else place[x] for x in subsets] for copy in map(set, copies)]
    group = []
    for order in permutations(range(5)):
        for flips in product((0, 1), repeat=5):
            p = [0] * 10
            for i in range(5):
                p[2 * i], p[2 * i + 1] = 2 * order[i] + flips[i], 2 * order[i] + 1 - flips[i]
            group.append(tuple(p))
    crossing = set(crossing)
    split = {x: sum(x >> 2 * i & 3 in (1, 2) for i in range(5)) for x in sets}
    order = sorted(sets, key=lambda x: (x not in crossing, -split[x], x))
    group = sorted(p for p in group if p != tuple(range(10)))
    if exclude:
        for name in ("F1", "F2", "F3", "F4"):
            bases = named(name)
            splits = {b for b in bases if full ^ b in bases}
            images = set()
            for q in pairings(tuple(range(10))):
                if not any(t in splits for t in transversals(q)):
                    to_standard = {e: i for i, e in enumerate(e for pair in q for e in pair)}
                    first = {mask(to_standard[e] for e in members(b)) for b in bases}
                    for p in [tuple(range(10)), *group]:
                        images.add(frozenset(move(b, p) for b in first))
            for image in sorted(map(sorted, images)):
                family = set(image)
                if is_lex_least(family, order, group, length):  # other images already violate the order constraints
                    clauses.append([-var[x] if x in family else var[x] for x in sets])
    for p in group:
        more, top = lex_clauses(order, var, p, length, top)
        clauses += more
    return clauses


def second_x10(length=40, exclude=True):
    """A rank-5 sparse paving matroid on ten elements other than X10 without M(K4) minor that is not strongly base reorderable.

    Variables: V(x) for the 252 five-element sets ("x is a circuit-hyperplane").  Two circuit-hyperplanes share at most three
    elements.  A minor M(K4) arises from two contracted elements and four circuit-hyperplanes containing them that induce four
    triples pairwise sharing one element, so no such four occur.  All proper block minors have a universally valid pairing by
    the classification in rank four (a sparse paving matroid has no minor J, because J is not paving), so every pairing of the
    ground set has a transversal that is a circuit-hyperplane.  The symmetries used are the 2175 permutations that move at most
    four elements.  The order prefers circuit-hyperplanes early.  X10 is excluded; with exclude=False it is a solution.
    """
    n = 10
    sets = [mask(c) for c in combinations(range(n), 5)]
    var = {x: i + 1 for i, x in enumerate(sets)}
    clauses = [[-var[x], -var[y]] for x, y in combinations(sets, 2) if (x & y).bit_count() == 4]
    clauses += [[var[t] for t in transversals(p)] for p in pairings(tuple(range(n)))]
    for z in combinations(range(n), 2):
        rest = [e for e in range(n) if e not in z]
        for six in combinations(rest, 6):
            triples = [mask(t) for t in combinations(six, 3)]
            for four in combinations(triples, 4):
                if all((x & y).bit_count() == 1 for x, y in combinations(four, 2)):
                    clauses.append([-var[mask(z) | t] for t in four])
    group = set()
    for k in (2, 3, 4):
        for moved in combinations(range(n), k):
            for image in permutations(moved):
                if all(a != b for a, b in zip(moved, image)):
                    p = list(range(n))
                    for a, b in zip(moved, image):
                        p[a] = b
                    group.add(tuple(p))
    group = sorted(group)
    top = len(sets)
    negated = {x: -v for x, v in var.items()}  # least vector of "x is a basis" = circuit-hyperplanes first
    if exclude:
        bases = named("X10")
        circuits = [x for x in sets if x not in bases]
        images = {frozenset(move(x, p) for x in circuits) for p in permutations(range(n))}
        for image in sorted(map(sorted, images)):
            family = set(image)
            if is_lex_least({x for x in sets if x not in family}, sets, group, length):
                clauses.append([-var[x] for x in image])
    for p in group:
        more, top = lex_clauses(sets, negated, p, length, top)
        clauses += more
    return clauses


def core_conditions(splits, r):
    """Conditions (H) and (S), the latter for two exchanges, for a subfamily C of the given complement-closed family of r-sets.

    One variable for each complementary pair.  Every trail core inside the family, and in particular the set of bases of every
    identically self-dual matroid inside it, satisfies them.
    """
    n, full = 2 * r, (1 << 2 * r) - 1
    var = {}
    for x in sorted(splits):
        if x & 1:
            var[x] = var[full ^ x] = len(var) // 2 + 1
    clauses = []
    for x in sorted(splits):
        inside, outside = members(x), members(full ^ x)
        for k in range(1, r + 1):
            for ps in combinations(inside, k):
                for qs in combinations(outside, r + 1 - k):
                    arcs = {x ^ 1 << p ^ 1 << q for p in ps for q in qs}
                    clause = {-var[x], *(var[y] for y in arcs if y in var)}
                    if not any(-v in clause for v in clause):
                        clauses.append(sorted(clause))
        for p1, p2 in permutations(inside, 2):
            for q1, q2 in permutations(outside, 2):
                first, second = x ^ 1 << p1 ^ 1 << q1, x ^ 1 << p2 ^ 1 << q2
                if first not in var or second not in var:
                    continue
                clause = {-var[x], -var[first], -var[second]}
                clause.update(var[y] for y in (x ^ 1 << p1 ^ 1 << q2, first ^ 1 << p2 ^ 1 << q2) if y in var)
                if not any(-v in clause for v in clause):
                    clauses.append(sorted(clause))
    assert n == 2 * r
    return clauses, var


def trail_core(name):
    """A trail core (or an identically self-dual matroid) inside the valid splits of a named rank-5 block."""
    bases = named(name)
    splits = {b for b in bases if 1023 ^ b in bases}
    clauses, var = core_conditions(splits, 5)
    return [*clauses, sorted(set(var.values()))]


def core_without_exchange(r, distance):
    """A trail core of r-sets of a 2r-set that violates basis exchange at members A, B with |A - B| = distance.

    By symmetry A = {0, ..., r-1}, B = {distance, ..., distance+r-1}, and 0 cannot be exchanged into B.  For distance 1 a
    violation is impossible, and for distance r, where B is the complement of A, it contradicts (H).
    """
    clauses, var = core_conditions({mask(c) for c in combinations(range(2 * r), r)}, r)
    a, b = mask(range(r)), mask(range(distance, distance + r))
    clauses += [[var[a]], [var[b]]]
    clauses += [[-var[a ^ 1 | 1 << q]] for q in range(r, r + distance)]
    return clauses


STATEMENTS = {
    "fifth_failure": (fifth_failure, (), "a fifth rank-5 block without M(K4) and J minors with a universally invalid pairing"),
    **{
        f"trail_core_B{i}": (trail_core, (f"B{i}",), f"a trail core or identically self-dual matroid in B{i}")
        for i in range(1, 13)
    },
    **{
        f"core_exchange_{r}_{d}": (core_without_exchange, (r, d), f"a trail core of rank {r} violating exchange at distance {d}")
        for r in (3, 4, 5, 6)
        for d in range(2, r)
    },
}
