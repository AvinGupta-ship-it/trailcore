"""Checker for rerouting certificates.  Python standard library only; shares no code with the package.

A certificate lists a matroid N of rank r on 2r elements (bases) and a family C of r-subsets.  Checked:
  1. the bases satisfy the exchange axiom;
  2. C is nonempty, closed under complement, and every member and its complement are bases;
  3. at every X in C the empty word is extendable (definitions below), so C is a rerouting system;
  4. as an end-to-end test, random gluings of copies of N are coloured by the trail algorithm.

A word is a tuple of pairs (p, q), p in X and q outside X, all distinct.  It is tame if all its one-pass deletions are tame and
either the exchange of all its elements gives a member of C or one of its shortcuts is tame.  It is extendable if it is tame and
every unused p has an unused q such that the longer word is extendable.

usage: python verify_rerouting.py FILE [FILE ...]
"""

import json
import random
import sys


def is_matroid(bases):
    return all(any((a - {x}) | {y} in bases for y in b - a) for a in bases for b in bases for x in a - b)


class Node:
    """Words at one member X of C, evaluated on demand."""

    def __init__(self, family, ground, x):
        self.family, self.x, self.out = family, x, ground - x
        self.tame_memo, self.ext_memo = {}, {}

    def result(self, word):
        return (self.x - {p for p, _ in word}) | {q for _, q in word}

    def shortcut_plans(self, m):
        """Increasing sequences of passes, ending with m - 1, after which the trail leaves; at least one pass is saved."""

        def rec(first):
            yield [m - 1]
            for leave in range(first, m - 1):
                for rest in rec(leave + 1):
                    yield [leave] + rest

        return [plan for plan in rec(0) if len(plan) < m]

    def shorten(self, word, plan):
        entries = [0] + [leave + 1 for leave in plan[:-1]]
        return tuple((word[i][0], word[j][1]) for i, j in zip(entries, plan))

    def tame(self, word):
        if word not in self.tame_memo:
            value = all(self.tame(word[:i] + word[i + 1 :]) for i in range(len(word)))
            if value and self.result(word) not in self.family:
                value = any(self.tame(self.shorten(word, plan)) for plan in self.shortcut_plans(len(word)))
            self.tame_memo[word] = value
        return self.tame_memo[word]

    def extendable(self, word):
        if word not in self.ext_memo:
            value = self.tame(word)
            if value:
                free_p = self.x - {p for p, _ in word}
                free_q = self.out - {q for _, q in word}
                value = all(any(self.extendable(word + ((p, q),)) for q in free_q) for p in free_p)
            self.ext_memo[word] = value
        return self.ext_memo[word]


def colour(nodes, ground, links, count, rng):
    """Colour a gluing of `count` copies; returns red sets and the number of trails and shortcuts used."""
    family = sorted(nodes, key=sorted)
    red, mate, trails, cuts = [rng.choice(family) for _ in range(count)], {}, 0, 0
    for a, b in links:
        if (a[1] in red[a[0]]) == (b[1] in red[b[0]]):
            if a[1] not in red[a[0]]:
                red = [ground - x for x in red]
            trails += 1
            trail, port = [], a
            while port is not None:
                v, p = port
                word = tuple((s, t) for w, s, t in trail if w == v)
                node = nodes[red[v]]
                q = next(q for q in sorted(node.out - {t for _, t in word}) if node.extendable(word + ((p, q),)))
                trail.append((v, p, q))
                port = mate.get((v, q))
            while True:
                for v in sorted({w for w, _, _ in trail}):
                    at = [i for i, step in enumerate(trail) if step[0] == v]
                    word, node = tuple(trail[i][1:] for i in at), nodes[red[v]]
                    if node.result(word) in nodes:
                        continue
                    plan = next(p for p in node.shortcut_plans(len(at)) if node.tame(node.shorten(word, p)))
                    new, entry = trail[: at[0]], 0
                    for leave in plan:
                        new.append((v, trail[at[entry]][1], trail[at[leave]][2]))
                        new += trail[at[leave] + 1 : at[leave + 1] if leave + 1 < len(at) else len(trail)]
                        entry = leave + 1
                    assert len(new) < len(trail)
                    trail, cuts = new, cuts + 1
                    break
                else:
                    break
            for v in {w for w, _, _ in trail}:
                red[v] = nodes[red[v]].result([step[1:] for step in trail if step[0] == v])
        mate[a], mate[b] = b, a
    return red, trails, cuts


def main(path):
    with open(path, encoding="utf-8") as handle:
        data = json.load(handle)
    ground, r = frozenset(range(data["ground_set"])), data["rank"]
    bases = {frozenset(b) for b in data["bases"]}
    family = {frozenset(b) for b in data["core_bases"]}
    assert len(ground) == 2 * r and all(len(b) == r for b in bases) and is_matroid(bases), "not a matroid"
    assert family and all(ground - x in family and x in bases for x in family), (
        "C is not a complement-closed family of valid splits"
    )
    nodes = {x: Node(family, ground, x) for x in family}
    for x, node in nodes.items():
        assert node.extendable(()), ("the empty word is not extendable at", sorted(x))
    rng, trails, cuts = random.Random(1), 0, 0
    for _ in range(60):
        count = rng.choice([1, 1, 2, 3, 6, 12])
        ports = [(v, p) for v in range(count) for p in ground]
        rng.shuffle(ports)
        links = list(zip(ports[::2], ports[1::2]))
        red, t, c = colour(nodes, ground, links, count, rng)
        assert all(x in family for x in red) and all((p in red[v]) != (q in red[w]) for (v, p), (w, q) in links)
        trails, cuts = trails + t, cuts + c
    print(
        f"{data.get('object', path)}: {len(bases)} bases, rerouting system with {len(family) // 2} complementary pairs;",
        f"60 random gluings coloured with {trails} trails and {cuts} shortcuts. CERTIFICATE VERIFIED",
    )


if __name__ == "__main__":
    for name in sys.argv[1:]:
        main(name)
