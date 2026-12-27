"""Named matroids of the theory."""

from __future__ import annotations

import json
from functools import cache, lru_cache
from importlib import resources
from itertools import combinations
from typing import Any

from .bits import mask
from .blocks import Relation
from .matroid import Matroid

CRITICAL = tuple(f"B{i}" for i in range(1, 13))
FAILURES = tuple(f"F{i}" for i in range(1, 5))
SELF_DUAL = ("AG(3,2)", "AG(3,2)+U(1,2)", "D168", "D182")


@lru_cache(maxsize=1)
def _data() -> dict[str, Any]:
    text = resources.files("trailcore").joinpath("data/named.json").read_text(encoding="utf-8")
    out: dict[str, Any] = json.loads(text)
    return out


def names() -> list[str]:
    """All names accepted by :func:`named`."""
    return ["M(K4)", "Fano", *_data()]


@cache
def named(name: str) -> Matroid:
    """A named matroid: M(K4), Fano, J, X10, F1-F4 (no Koenig property), B1-B12 (no trail core;
    B10, B11 and B12 have the Koenig property, the others are open), and the identically self-dual matroids of rank at most five
    without universally valid pairing: AG(3,2), AG(3,2)+U(1,2), D168 and D182."""
    if name in ("M(K4)", "MK4"):
        return Matroid.graphic(combinations(range(4), 2))
    if name == "Fano":
        return Matroid.linear([[i & 1, i >> 1 & 1, i >> 2 & 1] for i in range(1, 8)], 2)
    try:
        entry = _data()[name]
    except KeyError:
        raise KeyError(f"unknown matroid {name!r}; known: {', '.join(names())}") from None
    n, r = entry["ground_set"], entry["rank"]
    if "bases" in entry:
        return Matroid.from_bases(n, entry["bases"])
    if "circuit_hyperplanes" in entry:
        return Matroid.sparse_paving(n, r, entry["circuit_hyperplanes"])
    missing = {mask(b) for b in entry["nonbases"]}
    return Matroid(n, (x for x in map(mask, combinations(range(n), r)) if x not in missing))


def x10_core() -> Relation:
    """The bases of an identically self-dual matroid inside the valid splits of X10."""
    return frozenset(mask(b) for b in _data()["X10"]["core"])
