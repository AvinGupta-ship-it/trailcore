"""E03.  Reducible configurations for the critical relations B1-B11.

Steps, all exhaustive:
 1. no universally invalid pairing (gluings of one copy);
 2. links of a node to itself: classes of contractions without a pairing cube, and none after two such links;
 3. two nodes joined by t links, for every t up to the first value without irreducible configurations;
 4. three nodes, for the multiplicities left over by step 3;
 5. deduction: multiplicity patterns of closed gluings with k nodes that avoid all reducible configurations.

If no pattern is left for k <= K, every gluing with at most K copies has a proper colouring.
"""

from __future__ import annotations

import argparse
from itertools import combinations, combinations_with_replacement, product

from common import WORK, automorphisms, critical_types, run, save, write_types

from trailcore.blocks import contract_link, cube_pairing, empty_pairing
from trailcore.named import CRITICAL

Pattern = tuple[tuple[str, ...], tuple[int, ...]]


def pair_run(a: str, b: str, t: int) -> tuple[int, int, list[str]]:
    words = run("pairs", "types.txt", a, b, t, "list").split()
    return (
        int(words[words.index("configurations") + 1]),
        int(words[words.index("irreducible") + 1]),
        words[words.index("irreducible") + 2 :],
    )


def expand(a: str, b: str, items: list[str], group: dict[str, list[tuple[int, ...]]]) -> set[str]:
    """All labelled configurations equivalent to the listed ones."""
    out = set()
    for item in items:
        x, y = item.split("-")
        for f, g in product(group[a], group[b]):
            pairs = sorted((f[int(i)], g[int(j)]) for i, j in zip(x, y, strict=True))
            out.add("".join(str(i) for i, _ in pairs) + "-" + "".join(str(j) for _, j in pairs))
            if a == b:
                turned = sorted((j, i) for i, j in pairs)
                out.add("".join(str(i) for i, _ in turned) + "-" + "".join(str(j) for _, j in turned))
    return out


def patterns(types: list[str], ports: dict[str, int], bound: dict[tuple[str, str], int], k: int) -> list[Pattern]:
    """Multiplicity patterns of closed gluings with k nodes within the pair bounds."""
    out = []
    pairs = list(combinations(range(k), 2))
    for kinds in combinations_with_replacement(types, k):
        limit = [bound[kinds[i], kinds[j]] for i, j in pairs]

        def fill(index: int, left: list[int], chosen: tuple[int, ...], kinds=kinds, limit=limit) -> None:
            if index == len(pairs):
                if not any(left):
                    out.append((kinds, chosen))
                return
            i, j = pairs[index]
            if j == i + 1 and i and left[i - 1]:
                return
            for m in range(min(limit[index], left[i], left[j]) + 1):
                left[i] -= m
                left[j] -= m
                fill(index + 1, left, (*chosen, m))
                left[i] += m
                left[j] += m

        fill(0, [ports[x] for x in kinds], ())
    return out


def contains(pattern: Pattern, triple: Pattern) -> bool:
    """True if some three nodes carry at least the links of the reducible triple."""
    kinds, multiplicity = pattern
    k = len(kinds)
    value = dict(zip(combinations(range(k), 2), multiplicity, strict=True))
    (x, y, z), (xy, xz, yz) = triple
    for i in range(k):
        for j in range(k):
            for h in range(k):
                if len({i, j, h}) == 3 and (kinds[i], kinds[j], kinds[h]) == (x, y, z):
                    get = lambda p, q: value[min(p, q), max(p, q)]  # noqa: E731
                    if get(i, j) >= xy and get(i, h) >= xz and get(j, h) >= yz:
                        return True
    return False


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--skip-large", action="store_true", help="omit the triangle runs with more than 10^7 configurations"
    )
    args = parser.parse_args()
    types = critical_types()
    write_types(types)
    group = {k: automorphisms(r, n) for k, (n, r) in types.items()}
    results = {}
    for name in CRITICAL:
        n, relation = types[name]
        record: dict[str, object] = {"automorphisms": len(group[name]), "valid_splits": len(relation) // 2}
        assert cube_pairing(relation, n) is None and empty_pairing(relation, n) is None
        family = [k for k in types if k.split("/")[0] == name]
        for link in combinations(range(10), 2):
            rest = contract_link(relation, 10, *link)
            for second in combinations(range(8), 2):
                assert cube_pairing(contract_link(rest, 8, *second), 6) is not None
        record["irreducible_self_link_classes"] = family[1:]
        bound: dict[tuple[str, str], int] = {}
        lists: dict[tuple[str, str, int], list[str]] = {}
        table = []
        for a, b in combinations_with_replacement(family, 2):
            for t in range(2, 7):
                total, bad, items = pair_run(a, b, t)
                table.append({"nodes": [a, b], "links": t, "configurations": total, "irreducible": bad})
                lists[a, b, t] = items
                if bad == 0:
                    bound[a, b] = bound[b, a] = t - 1
                    break
            else:
                raise AssertionError("no bound found")
        record["pairs"] = table

        reducible: list[Pattern] = []
        triples = []

        def test(kinds: tuple[str, str, str], links: tuple[int, int, int], star: bool = False) -> None:
            """Test all triangles.

            The first pair is taken up to automorphisms and, if the roles of its two nodes are the same, up to their
            exchange; otherwise both orientations are used.
            """
            x, y, z = kinds
            files = []
            for index, (a, b, t) in enumerate(((x, y, links[0]), (x, z, links[1]), (y, z, links[2]))):
                if index == 2 and star:
                    files.append("*")
                    continue
                items = lists[a, b, t]
                chosen = items if index == 0 else sorted(expand(a, b, items, group))
                if index == 0 and links[1] != links[2]:
                    assert x == y
                    chosen = sorted({*items, *("-".join(reversed(item.split("-"))) for item in items)})
                path = WORK / f"list{index}.txt"
                path.write_text("\n".join(chosen) + "\n", encoding="utf-8")
                files.append(path.name)
            words = run("triples", "types.txt", x, y, z, *files, *([links[2]] if star else [])).split()
            total, bad = (int(words[words.index(w) + 1]) for w in ("configurations", "irreducible"))
            triples.append({"nodes": list(kinds), "links": list(links), "configurations": total, "irreducible": bad})
            if bad == 0:
                reducible.append((kinds, links))

        b = name
        if bound[b, b] == 4:
            test((b, b, b), (4, 4, 2), star=True)
            test((b, b, b), (4, 3, 3))
            for c in family[1:]:
                test((b, b, c), (4, 3, 3))
        elif bound[b, b] == 3 and not (args.skip_large and name == "B5"):
            test((b, b, b), (3, 3, 2), star=True)
        for c in family[1:]:
            if bound[b, b] == 3:
                test((c, c, c), (2, 2, 2), star=True)
        record["triangles"] = triples

        ports = {k: types[k][0] for k in family}
        survivors = {}
        largest = 1
        for k in range(2, 7):
            left = [p for p in patterns(family, ports, bound, k) if not any(contains(p, t) for t in reducible)]
            survivors[str(k)] = [[list(kinds), list(m)] for kinds, m in left[:6]]
            if left:
                break
            largest = k
        record["every_gluing_colourable_up_to_copies"] = largest
        record["surviving_patterns"] = survivors
        results[name] = record
        print(name, "every gluing with at most", largest, "copies has a proper colouring", flush=True)
    save("critical_configurations", {"relations": results, "scope": "exhaustive over the stated configurations"})


if __name__ == "__main__":
    main()
