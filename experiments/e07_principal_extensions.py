"""E07.  Principal extensions of matroids that have the Koenig property without being strongly base reorderable.

A class of matroids is complete if it is closed under principal extension, direct sums, minors and duals.  For X10, B10, B11
and B12 every principal extension by one element (one flat from each orbit of the automorphism group) is formed and its status
decided as far as the certificates reach.  A negative answer would show that the class with the Koenig property is not complete.
"""

from __future__ import annotations

import argparse
from collections import Counter

from common import automorphisms, save

from trailcore import koenig_status, named
from trailcore.bits import members


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", default=["X10", "B10", "B11", "B12"])
    args = parser.parse_args()
    rows = []
    for name in args.names:
        m = named(name)
        group = automorphisms(m.bases, m.ground)
        flats = {m.closure(x) for x in range(1 << m.ground)}
        orbits: dict[int, int] = {}
        for f in sorted(flats):
            orbits.setdefault(min(sum(1 << p[e] for e in members(f)) for p in group), f)
        tally: Counter[str] = Counter()
        for f in orbits.values():
            extension = m.principal_extension(f)
            status = koenig_status(extension)
            tally[status.answer] += 1
            rows.append(
                {
                    "matroid": name,
                    "flat": members(f),
                    "rank_of_flat": m.rank_of(f),
                    "status": status.answer,
                    "certificates": status.methods,
                    "critical": [[b.rank, len(b.bases), b.canonical_form().hex()[:24]] for b in status.critical],
                }
            )
        print(name, "automorphisms", len(group), "orbits of flats", len(orbits), dict(tally), flush=True)
    save("principal_extensions", {"rows": rows, "scope": "all principal extensions by one element, up to symmetry"})


if __name__ == "__main__":
    main()
