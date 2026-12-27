"""Writes NoReroutingB.lean, and with the argument --exits the lists in BTen.lean, BEleven.lean and BTwelve.lean.

For each of the matroids B1, ..., B9 the valid splits are removed one after another: a valid split X can be removed if the
player who chooses the entries has a strategy that leads to a word which is not tame for the remaining family.  A strategy is
a list of pairs (number of a word, next entry).

For B10, B11 and B12 the family of all valid splits is a rerouting system.  For every valid split X and every first entry there is
a bijection from X to its complement such that all words that begin with this entry, or do not contain it, and leave through the
images of the entries are tame.  The bijections with the smallest number of exchanges outside the family are written.
"""

from __future__ import annotations

import json
import sys
from functools import lru_cache
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FULL = 1023
Word = tuple[tuple[int, int], ...]


def valid_splits(name: str) -> set[int]:
    entry = json.loads((ROOT.parent / "src" / "trailcore" / "data" / "named.json").read_text(encoding="utf-8"))[name]
    sets = [x for x in range(FULL + 1) if x.bit_count() == 5]
    if "bases" in entry:
        bases = {sum(1 << e for e in b) for b in entry["bases"]}
    else:
        missing = {sum(1 << e for e in b) for b in entry.get("nonbases", entry.get("circuit_hyperplanes", []))}
        bases = set(sets) - missing
    return {x for x in bases if FULL ^ x in bases}


def jumps(s: Word) -> list[Word]:
    return [(*s[:i], (s[i][0], s[j][1]), *s[j + 1 :]) for i in range(len(s)) for j in range(i + 1, len(s))]


def exchange(x: int, s: Word) -> int:
    for p, _ in s:
        x &= ~(1 << p)
    for _, q in s:
        x |= 1 << q
    return x


def number(s: Word) -> int:
    out = 0
    for p, q in reversed(s):
        out = 256 * out + 16 * p + q + 1
    return out


def strategy(family: set[int], x: int) -> tuple[int, list[tuple[int, int]]] | None:
    """The smallest strategy tree, as its number of nodes and the list of answers."""
    inside = [e for e in range(10) if x >> e & 1]
    outside = [e for e in range(10) if not x >> e & 1]

    @lru_cache(None)
    def wild(s: Word) -> bool:
        if any(wild(s[:i] + s[i + 1 :]) for i in range(len(s))):
            return True
        return exchange(x, s) not in family and all(dead(t) for t in jumps(s))

    @lru_cache(None)
    def dead(s: Word) -> bool:
        return wild(s) and all(dead(t) for t in jumps(s))

    @lru_cache(None)
    def best(s: Word) -> tuple[int, list[tuple[int, int]]] | None:
        if wild(s):
            return 1, []
        found = None
        for p in inside:
            if any(p == a for a, _ in s):
                continue
            size, answers = 1, [(number(s), p)]
            for q in outside:
                if any(q == b for _, b in s):
                    continue
                child = best((*s, (p, q)))
                if child is None or (found and size + child[0] >= found[0]):
                    break
                size, answers = size + child[0], answers + child[1]
            else:
                found = size, answers
        return found

    return best(())


def removal(name: str) -> list[tuple[int, list[tuple[int, int]]]]:
    family, out = valid_splits(name), []
    while family:
        found = [(t, x) for x in sorted(family) if x & 1 and (t := strategy(family, x)) is not None]
        if not found:
            raise RuntimeError(f"{name} contains a rerouting system")
        for (_, answers), x in sorted(found, key=lambda f: (f[0][0], f[1])):
            out.append((x, answers))
            family -= {x, FULL ^ x}
    return out


def exits(family: set[int], x: int) -> list[list[int]]:
    """For every first entry the exits that belong to the members of x."""
    inside = [e for e in range(10) if x >> e & 1]
    outside = [e for e in range(10) if not x >> e & 1]

    @lru_cache(None)
    def tame(s: Word) -> bool:
        return all(tame(s[:i] + s[i + 1 :]) for i in range(len(s))) and (exchange(x, s) in family or any(map(tame, jumps(s))))

    rows = []
    for first in range(5):
        words = [w for m in range(1, 6) for w in permutations(range(5), m) if w[0] == first or first not in w]
        best: tuple[int, list[int]] | None = None
        for images in permutations(outside):
            chosen = [tuple((inside[i], images[i]) for i in w) for w in words]
            if all(map(tame, chosen)):
                count = sum(exchange(x, w) not in family for w in chosen)
                if best is None or count < best[0]:
                    best = count, list(images)
        if best is None:
            raise RuntimeError(f"no bijection for {x}")
        rows.append(best[1])
    return rows


def wrap(items: list[str], width: int = 118) -> str:
    lines, line = [], "  ["
    for i, t in enumerate(items):
        t += ", " if i + 1 < len(items) else "]"
        if len(line) + len(t.rstrip()) > width:
            lines.append(line.rstrip())
            line = "   "
        line += t
    return "\n".join([*lines, line])


HEADER = """import Trailcore.NoRerouting
import Trailcore.BOneToFour
import Trailcore.BFiveToNine

/-!
# The matroids `B₁, …, B₉` contain no rerouting system

Computation 13.4. The lists are written by `scripts/rerouting.py`: valid splits in the order of their removal, each with a
strategy given by numbers of words and entries.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset
"""


def main() -> None:
    if sys.argv[1:2] == ["--exits"]:
        for name in sys.argv[2:]:
            family = valid_splits(name)
            print(f"def rerouting{name} : List (ℕ × List (List ℕ)) := [")
            print(",\n".join(f"  ({x}, {exits(family, x)})" for x in sorted(family)) + "]")
        return
    text = HEADER
    for i in range(1, 10):
        name = f"B{i}"
        rows = removal(name)
        depth = 1 + max((n.bit_length() + 7) // 8 for _, answers in rows for n, _ in answers)
        items = [f"({x}, [{', '.join(f'({n}, {p})' for n, p in answers)}])" for x, answers in rows]
        good = min(x for x in valid_splits(name))
        text += f"""
/-- The removal of the valid splits of `{name}`. -/
def removal{name} : List (ℕ × List (ℕ × ℕ)) :=
{wrap(items)}

/-- The bases of `{name}` contain no rerouting system on the ground set, and `{name}` is not reroutable. -/
theorem {name}_no_rerouting : (¬ ∃ C, IsRerouting univ C ∧ ∀ Y ∈ C, {name}.IsBase ((Y : Finset (Fin 10)) : Set (Fin 10))) ∧
    ¬ Reroutable {name} := by
  have h := no_rerouting_of_ok bases{name}_ok (n := {depth + 1}) (d := {depth}) (l := removal{name}) (by decide +kernel)
  exact ⟨h, not_reroutable_of_ok bases{name}_ok h (A := {good}) (by decide +kernel)⟩
"""
    (ROOT / "Trailcore" / "NoReroutingB.lean").write_text(text + "\nend Trailcore\n", encoding="utf-8")


if __name__ == "__main__":
    main()
