"""Write the refutations that `load_refutation` reads.

Every clause comes with a description from which the Lean function `Rules.gen` recomputes it.  The solver output is not trusted:
the kernel of Lean checks the axioms against their descriptions and every step by unit propagation.

    python3 refutations.py --cadical PATH [name ...]
"""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from collections.abc import Callable, Iterable, Iterator
from itertools import combinations, permutations, product
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent / "Trailcore" / "data"
DIGITS = "0123456789abcdefghijklmnopqrstuv"

Clause = tuple[int, int]  # positive and negative variables as bit masks; the variable of a set is its bit mask
Item = tuple[Clause, list[int]]


def mask(elements: Iterable[int]) -> int:
    out = 0
    for e in elements:
        out |= 1 << e
    return out


def members(x: int) -> list[int]:
    return [e for e in range(x.bit_length()) if x >> e & 1]


def image(g: list[int] | tuple[int, ...], x: int) -> int:
    return mask(g[e] for e in members(x))


def subsets(m: int, r: int) -> list[int]:
    return [mask(c) for c in combinations(range(m), r)]


def pairings(items: list[int]) -> Iterator[list[int]]:
    if not items:
        yield []
        return
    for i in range(1, len(items)):
        for rest in pairings(items[1:i] + items[i + 1 :]):
            yield [items[0], items[i], *rest]


def transversals(pairs: list[int]) -> list[int]:
    out = [0]
    for i in range(0, len(pairs), 2):
        out = [x | 1 << e for x in out for e in pairs[i : i + 2]]
    return out


# reference matroids ------------------------------------------------------------------------------------------------------------

K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def k4_nonbases() -> list[int]:
    """The triangles of K4, with the edges numbered as in the list above."""
    return [mask(i for i, e in enumerate(K4) if v not in e) for v in range(4)]


def det3(rows: list[list[int]]) -> int:
    if not rows:
        return 1
    total = 0
    for j, a in enumerate(rows[0]):
        if a:
            total += (-1) ** j * a * det3([r[:j] + r[j + 1 :] for r in rows[1:]])
    return total % 3


def j_nonbases() -> list[int]:
    """The dependent sets of four columns of [I | A] over the field with three elements."""
    a = [[0, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]]
    columns = [[int(i == j) for i in range(4)] for j in range(4)] + [[a[i][j] for i in range(4)] for j in range(4)]
    return [x for x in subsets(8, 4) if det3([columns[e] for e in members(x)]) == 0]


class Pattern:
    def __init__(self, size: int, rank: int, nonbases: list[int]) -> None:
        self.size, self.outs = size, sorted(nonbases)
        self.ins = [x for x in subsets(size, rank) if x not in set(nonbases)]

    def lean(self) -> str:
        return f"⟨{self.size}, {self.ins}, {self.outs}⟩"

    def places(self) -> list[tuple[int, ...]]:
        """One permutation for every different copy of the pattern."""
        seen, out = set(), []
        for g in permutations(range(self.size)):
            key = frozenset(image(g, x) for x in self.outs)
            if key not in seen:
                seen.add(key)
                out.append(g)
        return out


MK4 = Pattern(6, 3, k4_nonbases())
J = Pattern(8, 4, j_nonbases())


# clauses -----------------------------------------------------------------------------------------------------------------------


def exchange(sets: list[int]) -> Iterator[Item]:
    for a in sets:
        for b in sets:
            if (a & ~b).bit_count() > 1:
                for e in members(a & ~b):
                    yield (mask(a ^ 1 << e | 1 << f for f in members(b & ~a)), mask((a, b))), [0, a, b, e]


def irreducible(m: int) -> Iterator[Item]:
    for p in pairings(list(range(m))):
        yield (0, mask(transversals(p))), [1, *p]


def avoid(m: int, r: int, pattern: Pattern, index: int) -> Iterator[Item]:
    extra = r - pattern.ins[0].bit_count()
    if extra < 0 or pattern.size + extra > m:
        return
    places = pattern.places()
    for c in combinations(range(m), extra):
        base = mask(c)
        for chosen in combinations([e for e in range(m) if e not in c], pattern.size):
            for g in places:
                at = [chosen[i] for i in g]
                yield (
                    (mask(image(at, x) | base for x in pattern.outs), mask(image(at, x) | base for x in pattern.ins)),
                    [2, index, base, *at],
                )


def facts(xs: list[int]) -> Iterator[Item]:
    for x in xs:
        yield (1 << x, 0), [3, x]


def lexicographic(order: list[int], group: Iterable[tuple[int, ...]], depth: int) -> Iterator[Item]:
    """The family is not smaller than its images: at the first set x, in the given order, on which it differs from the image
    under g it contains x.  Only the first `depth` sets moved by g are used, and clauses that contain another one are dropped."""
    found: dict[Clause, list[int]] = {}
    for g in group:
        moved = []
        for x in order:
            y = image(g, x)
            if y != x:
                moved.append((x, y))
                if len(moved) == depth:
                    break
        for k, (x, y) in enumerate(moved):
            for values in product((0, 1), repeat=k):
                value: dict[int, int] = {}
                if any(value.setdefault(z, v) != v for pair, v in zip(moved, values, strict=False) for z in pair):
                    continue
                if value.setdefault(x, 0) != 0 or value.setdefault(y, 1) != 1:
                    continue
                clause = mask(z for z, v in value.items() if not v), mask(z for z, v in value.items() if v)
                found.setdefault(clause, [4, *clause, *g])
    size = lambda c: c[0].bit_count() + c[1].bit_count()  # noqa: E731
    short = [c for c in found if size(c) <= 3]
    for c in sorted(found, key=lambda c: (size(c), c)):
        if size(c) <= 3 or not any(s[0] & ~c[0] == 0 and s[1] & ~c[1] == 0 for s in short):
            yield c, found[c]


# solving and writing -----------------------------------------------------------------------------------------------------------


def solve(items: list[Item], cadical: str, options: list[str]) -> tuple[list[int], list[tuple[Clause, list[int]]]]:
    """Numbers of the axioms used, and the steps with hints: a negative hint -i-1 is axiom i, others are earlier steps."""
    variables = sorted({x for (p, n), _ in items for x in members(p | n)})
    index = {x: i + 1 for i, x in enumerate(variables)}
    with tempfile.TemporaryDirectory() as directory:
        cnf, proof = Path(directory) / "f.cnf", Path(directory) / "f.lrat"
        with cnf.open("w") as f:
            f.write(f"p cnf {len(variables)} {len(items)}\n")
            for (p, n), _ in items:
                f.write(" ".join([*(str(index[x]) for x in members(p)), *(str(-index[x]) for x in members(n)), "0"]) + "\n")
        run = subprocess.run(
            [cadical, "--lrat", "--binary=false", "-q", *options, str(cnf), str(proof)], capture_output=True, check=False
        )
        if run.returncode != 20:
            raise RuntimeError("the formula is satisfiable or the solver failed")
        steps: dict[int, tuple[list[int], list[int]]] = {}
        order = []
        for line in proof.open():
            t = line.split()
            if t[1] == "d":
                continue
            z = t.index("0", 1)
            steps[int(t[0])] = [int(x) for x in t[1:z]], [int(x) for x in t[z + 1 : -1]]
            order.append(int(t[0]))
            if z == 1:
                break
    needed, core = {order[-1]}, set()
    for i in reversed(order):
        if i in needed:
            for h in steps[i][1]:
                (core if h <= len(items) else needed).add(h)
    axioms = sorted(core)
    kept = [i for i in order if i in needed]
    place = {h: -i - 1 for i, h in enumerate(axioms)} | {h: i for i, h in enumerate(kept)}
    out = []
    for i in kept:
        clause = mask(variables[x - 1] for x in steps[i][0] if x > 0), mask(variables[-x - 1] for x in steps[i][0] if x < 0)
        out.append((clause, [place[h] for h in steps[i][1]]))
    return [i - 1 for i in axioms], out


def number(x: int) -> str:
    s = DIGITS[x & 31]
    while x := x >> 5:
        s = DIGITS[x & 31] + s
    return s


def write(name: str, items: list[Item], cadical: str, tries: int = 6, shrink: int = 0) -> None:
    """Writes the best of several refutations.  Before that the axioms are replaced `shrink` times by those that were used."""
    for seed in range(shrink):
        items = [items[i] for i in solve(items, cadical, [f"--seed={seed}"])[0]]
    best = None
    for seed in range(tries):
        axioms, steps = solve(items, cadical, [f"--seed={seed}"])
        cost = sum(len(h) for _, h in steps) + 5 * len(axioms)
        if best is None or cost < best[0]:
            best = cost, axioms, steps
    assert best is not None
    _, axioms, steps = best
    rows: list[Iterable[int]] = [[len(axioms), len(axioms) + len(steps)]]
    rows += [items[i][1] for i in axioms]
    rows += [items[i][0] for i in axioms] + [c for c, _ in steps]
    rows += [[-h - 1 if h < 0 else len(axioms) + h for h in hints] for _, hints in steps]
    DATA.mkdir(exist_ok=True)
    (DATA / f"{name}.txt").write_text("".join(" ".join(map(number, r)) + "\n" for r in rows))
    print(name, "axioms", len(axioms), "steps", len(steps), "hints", sum(len(h) for _, h in steps), flush=True)


# identically self-dual matroids -----------------------------------------------------------------------------------------------


FANO = [mask((i, (i + 1) % 7, (i + 3) % 7)) for i in range(7)]


def self_dual_exceptions(rho: int) -> list[Pattern]:
    """The identically self-dual matroids of rank rho without universally valid pairing.

    AG(3,2): the 4-subsets of {0,...,7} with sum 0 in the group of binary vectors are not bases.  Direct sum of AG(3,2) and a
    circuit {8,9}.  D168: points 0,...,6 of the Fano plane and 7, 8, 9; the bases consist of a triple that is not a line and two
    of the other elements, or of the complement of such a triple in the plane and one of them.  D182: the spike with legs
    {i, i+5}; the sets that contain two legs, and the transversals with one or four elements in {0,...,4}, are not bases."""

    def total(x: int) -> int:
        out = 0
        for e in members(x):
            out ^= e
        return out

    planes = [x for x in subsets(8, 4) if total(x) == 0]
    if rho == 4:
        return [Pattern(8, 4, planes)]
    if rho < 5:
        return []
    triples = [x for x in subsets(7, 3) if x not in FANO]
    fano = {x | y << 7 for x in triples for y in (3, 5, 6)} | {127 ^ x | y << 7 for x in triples for y in (1, 2, 4)}

    def spike(x: int) -> bool:
        low, high = x & 31, x >> 5
        return (low & high).bit_count() < 2 and (low & high != 0 or low.bit_count() not in (1, 4))

    affine = {x | 1 << e for x in subsets(8, 4) if x not in planes for e in (8, 9)}
    families = [affine, fano, {x for x in subsets(10, 5) if spike(x)}]
    return [Pattern(10, 5, [x for x in subsets(10, 5) if x not in f]) for f in families]


def isomorphism(pattern: Pattern, bases: set[int]) -> tuple[int, ...] | None:
    """An isomorphism from the pattern to the matroid with the given bases, found by backtracking on numbers of bases."""
    m = pattern.size

    def table(sets: Iterable[int]) -> list[list[int]]:
        out = [[0] * m for _ in range(m)]
        for x in sets:
            for a in members(x):
                for b in members(x):
                    out[a][b] += 1
        return out

    source, target = table(pattern.ins), table(bases)

    def extend(g: tuple[int, ...]) -> tuple[int, ...] | None:
        k = len(g)
        if k == m:
            return g if {image(g, x) for x in pattern.ins} == bases else None
        for v in range(m):
            fits = v not in g and source[k][k] == target[v][v] and all(source[k][i] == target[v][g[i]] for i in range(k))
            if fits and (found := extend((*g, v))) is not None:
                return found
        return None

    return extend(())


def model(items: list[Item], cadical: str) -> set[int] | None:
    """The sets that are true in a solution, or None."""
    variables = sorted({x for (p, n), _ in items for x in members(p | n)})
    index = {x: i + 1 for i, x in enumerate(variables)}
    with tempfile.NamedTemporaryFile("w", suffix=".cnf") as f:
        f.write(f"p cnf {len(variables)} {len(items)}\n")
        for (p, n), _ in items:
            f.write(" ".join([*(str(index[x]) for x in members(p)), *(str(-index[x]) for x in members(n)), "0"]) + "\n")
        f.flush()
        run = subprocess.run([cadical, "-q", f.name], capture_output=True, text=True, check=False)
    if run.returncode == 20:
        return None
    if run.returncode != 10:
        raise RuntimeError("the solver failed")
    true = {int(w) for line in run.stdout.splitlines() if line.startswith("v ") for w in line.split()[1:]}
    return {x for x in variables if index[x] in true}


def self_dual(rho: int, cadical: str, depth: int = 6) -> list[Item]:
    """An identically self-dual matroid of rank rho without universally valid pairing that is not one of the exceptions.  The
    clauses that exclude images of the exceptions are added as long as there are solutions.  The order of the sets contains
    one set of each complementary pair."""
    m = 2 * rho
    known, group, order = halves(rho)
    order = [x for x in order if x & 1]
    leader = [*lexicographic(order, group, depth)] if rho >= 4 else []
    items = [*facts(known), *exchange(subsets(m, rho)), *irreducible(m)]
    items += [((1 << ((1 << m) - 1 ^ x), 1 << x), [6, x]) for x in subsets(m, rho)]
    items += leader
    patterns, used = self_dual_exceptions(rho), set()
    while (bases := model(items, cadical)) is not None:
        found = [(i, g) for i, p in enumerate(patterns) if (g := isomorphism(p, bases)) is not None]
        if not found:
            raise RuntimeError("there is another matroid")
        i, g = found[0]
        # exclude all images under the group that satisfy the clauses for the order
        for h in group:
            place = tuple(h[e] for e in g)
            inside = mask(image(place, x) for x in patterns[i].ins)
            if inside in used or any(not pos & inside and not neg & ~inside for (pos, neg), _ in leader):
                continue
            used.add(inside)
            items.append(((mask(image(place, x) for x in patterns[i].outs), inside), [2, i, 0, *place]))
        print("excluded", len(used), "images", flush=True)
    return items


# trail cores -------------------------------------------------------------------------------------------------------------------


def key(m: int, x: int) -> int:
    """The member of a complementary pair that contains the element 0."""
    return x if x & 1 else (1 << m) - 1 ^ x


def core_conditions(family: list[int], m: int) -> Iterator[Item]:
    """Conditions (H) and (S), the latter for words with two passes, for a complement-closed subfamily of the given family.
    The variable of a set is that of the member of its complementary pair that contains 0."""
    r, full, inside = m // 2, (1 << m) - 1, set(family)
    for x in family:
        ps, qs = members(x), members(full ^ x)
        for k in range(1, r + 1):
            for a in combinations(ps, k):
                for b in combinations(qs, r + 1 - k):
                    pos = {key(m, y) for p in a for q in b if (y := x ^ 1 << p ^ 1 << q) in inside}
                    if key(m, x) not in pos:
                        yield (mask(pos), 1 << key(m, x)), [0, x, mask(a), mask(b)]
        for p1, p2 in permutations(ps, 2):
            for q1, q2 in permutations(qs, 2):
                first, second = x ^ 1 << p1 ^ 1 << q1, x ^ 1 << p2 ^ 1 << q2
                if first in inside and second in inside:
                    neg = {key(m, y) for y in (x, first, second)}
                    pos = {key(m, y) for y in (x ^ 1 << p1 ^ 1 << q2, first ^ 1 << p2 ^ 1 << q2) if y in inside}
                    if not pos & neg:
                        yield (mask(pos), mask(neg)), [1, x, p1, q1, p2, q2]


def no_core(name: str) -> list[Item]:
    """A trail core inside the valid splits of a matroid of rank five."""
    bases = named(name)
    splits = [x for x in bases if 1023 ^ x in bases]
    return [*core_conditions(splits, 10), ((mask({key(10, x) for x in splits}), 0), [2])]


def core_exchange(r: int, d: int) -> list[Item]:
    """A trail core of r-sets that violates exchange at A = {0, ..., r-1}, B = {d, ..., d+r-1}: the element 0 of A cannot be
    replaced by an element of B - A."""
    m = 2 * r
    a, b = mask(range(r)), mask(range(d, d + r))
    items = list(core_conditions(subsets(m, r), m))
    items += [((1 << key(m, x), 0), [3, x]) for x in (a, b)]
    return items + [((0, 1 << key(m, a ^ 1 | 1 << q)), [4, a ^ 1 | 1 << q]) for q in range(r, r + d)]


NAMED = Path(__file__).resolve().parent.parent.parent / "src" / "trailcore" / "data" / "named.json"


def named(name: str) -> set[int]:
    """Bases of a matroid of the data file of the package."""
    entry = json.loads(NAMED.read_text(encoding="utf-8"))[name]
    if "bases" in entry:
        return {mask(b) for b in entry["bases"]}
    missing = {mask(b) for b in entry.get("nonbases", entry.get("circuit_hyperplanes", []))}
    return {x for x in subsets(entry["ground_set"], entry["rank"]) if x not in missing}


# statements --------------------------------------------------------------------------------------------------------------------


def halves(rho: int) -> tuple[list[int], list[tuple[int, ...]], list[int]]:
    """Two complementary bases, the permutations that preserve the pair, and the order of the sets."""
    m = 2 * rho
    first = (1 << rho) - 1
    group = [g for a in permutations(range(rho)) for b in permutations(range(rho, m)) for g in (a + b, b + a)]
    near = sorted(x for x in subsets(m, rho) if (x & first).bit_count() == rho - 1)
    order = []
    for x in [*near, *sorted(subsets(m, rho))]:
        for y in (x, (1 << m) - 1 ^ x):
            if y not in order:
                order.append(y)
    return [first, first << rho], group, order


def small_rank(rho: int, depth: int = 9) -> list[Item]:
    """An irreducible block of rank rho without minors M(K4) and J."""
    m = 2 * rho
    known, group, order = halves(rho)
    items = [*facts(known), *exchange(subsets(m, rho)), *irreducible(m), *avoid(m, rho, MK4, 0), *avoid(m, rho, J, 1)]
    return [*items, *lexicographic(order, group, depth)] if rho == 4 else items


def failure(k: int, depth: int = 9) -> tuple[list[Item], list[int]]:
    """A block of rank five for which the pairing {0,1}, ..., {8,9} is universally invalid, with a valid split that contains k of
    the pairs, and without minors M(K4), J, F1, ..., F4.  Also returns the order of the sets."""
    m, r = 10, 5
    crossing = transversals(list(range(m)))
    first = mask(range(2 * k)) | mask(range(4 * k, m, 2))
    known = [first, 1023 ^ first]
    items = [*facts(known), *exchange(subsets(m, r)), *avoid(m, r, MK4, 0), *avoid(m, r, J, 1)]
    items += [((0, 1 << x | 1 << (1023 ^ x)), [5, x]) for x in crossing if x & 1]
    group = []
    for order in permutations(range(5)):
        for flips in product((0, 1), repeat=5):
            group.append(tuple(2 * i + (f ^ b) for i, f in zip(order, flips, strict=True) for b in (0, 1)))
    # copies of F1, ..., F4 for which the pairing is universally invalid; the clauses above exclude the others
    for i in range(1, 5):
        bases = named(f"F{i}")
        pattern = Pattern(m, r, [x for x in subsets(m, r) if x not in bases])
        seen = set()
        for p in pairings(list(range(m))):
            if any(x in bases and 1023 ^ x in bases for x in transversals(p)):
                continue
            place = [p.index(e) for e in range(m)]
            for g in group:
                at = [g[e] for e in place]
                copy = frozenset(image(at, x) for x in pattern.outs)
                if copy not in seen and not any(x in copy for x in known):
                    seen.add(copy)
                    items.append(((mask(copy), mask(image(at, x) for x in pattern.ins)), [2, i + 1, 0, *at]))
    symmetric = [g for g in group if {image(g, x) for x in known} == set(known)]
    split = {x: sum(x >> 2 * i & 3 in (1, 2) for i in range(5)) for x in subsets(m, r)}
    ordered = sorted(split, key=lambda x: (split[x] != 5, -split[x], x))
    return [*items, *lexicographic(ordered, symmetric, depth)], ordered


STATEMENTS: dict[str, Callable[[str], list[Item]]] = {
    "rank1": lambda _: small_rank(1),
    "rank2": lambda _: small_rank(2),
    "rank3": lambda _: small_rank(3),
    "rank4": lambda _: small_rank(4),
    **{f"selfdual{r}": (lambda cadical, r=r: self_dual(r, cadical)) for r in range(1, 6)},
    "failure1": lambda _: failure(1)[0],
    "failure2": lambda _: failure(2)[0],
    **{f"core{r}_{d}": (lambda _, r=r, d=d: core_exchange(r, d)) for r in (3, 4, 5, 6) for d in range(2, r)},
    **{f"nocoreB{i}": (lambda _, i=i: no_core(f"B{i}")) for i in range(1, 13)},
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cadical", default="cadical")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    for name in args.names or STATEMENTS:
        write(
            name,
            STATEMENTS[name](args.cadical),
            args.cadical,
            *{"core6": (1, 40), "failu": (6, 40), "selfd": (6, 40)}.get(name[:5], (6, 0)),
        )


if __name__ == "__main__":
    main()
