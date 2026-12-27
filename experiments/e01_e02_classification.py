"""E01 and E02.  Classification of blocks of rank at most four, and a test of Theorem 6 on nine elements.

The catalogue comes from the package ``matroid-database`` (Y. Matsumoto, S. Moriyama, H. Imai, D. Bremner), which is not
redistributed here: ``pip install matroid-database``.  The kernel classify.cpp works from definitions and shares no code with
the package ``trailcore``.  Matroids of rank above four on nine elements are duals of listed ones, and all properties are
invariant under duality.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterator

from common import WORK, run, save

from trailcore.bits import mask
from trailcore.catalogue import KNOWN_COUNTS, matroids
from trailcore.matroid import Matroid


def database(n: int, r: int) -> Iterator[list[int]]:
    from matroid_database import all_matroids_bases

    for bases in all_matroids_bases(n, r):
        yield [mask(b) for b in bases]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elements", type=int, default=9, help="largest ground set")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    rows = []
    for n in range(1, args.elements + 1):
        for r in range(1, min(4, n) + 1):
            path = WORK / f"catalogue_{n}_{r}.txt"
            count = 0
            with path.open("w", encoding="utf-8") as out:
                for bases in database(n, r):
                    out.write(f"{n} {r} " + " ".join(map(str, bases)) + "\n")
                    count += 1
            bijection = None
            if n <= 8:
                with path.open(encoding="utf-8") as lines:
                    theirs = {Matroid(n, map(int, x.split()[2:]), check=False).canonical_form() for x in lines}
                ours = {m.canonical_form() for m in matroids(n, r)}
                bijection = theirs == ours and len(ours) == count == KNOWN_COUNTS[n][r]
                assert bijection, (n, r)
            with path.open(encoding="utf-8") as lines:
                text = run("classify", stdin=lines).strip()
            row = {k: int(v) for k, v in (item.split("=") for item in text.split())}
            assert row["disagreements"] == 0 and row["matroids"] == count
            rows.append({**row, "same_as_own_enumeration": bijection})
            print(text, flush=True)
            path.unlink()
    save(
        "classification", {"rows": rows, "source": "matroid-database 0.3", "scope": "exhaustive for the listed n and r"}
    )


if __name__ == "__main__":
    main()
