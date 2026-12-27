"""Certificates as JSON files.  Independent checkers are in the directory ``check``."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .bits import members
from .blocks import Relation, valid_splits
from .matroid import Matroid
from .typed import TypedGraph


def matroid_record(matroid: Matroid) -> dict[str, Any]:
    """Ground set, rank and sorted bases."""
    return {"ground_set": matroid.ground, "rank": matroid.rank, "bases": matroid.basis_lists()}


def obstruction_record(name: str, matroid: Matroid, graph: TypedGraph) -> dict[str, Any]:
    """Typed graph with covering number two and no proper 2-colouring."""
    names = {x for u, _, _ in graph.edges for x in [f"L:{u}"]}
    order = {x: f"L{i}" for i, x in enumerate(sorted(names, key=lambda s: (s != "L:centre", s)))}
    right = {x: f"R{i}" for i, x in enumerate(sorted({f"R:{v}" for _, v, _ in graph.edges}))}
    return {
        **matroid_record(matroid),
        "matroid": name,
        "left_right_type_edges": [[order[f"L:{u}"], right[f"R:{v}"], t] for u, v, t in graph.edges],
        "claim": "every star is a union of two independent sets; no 2-colouring has all colour classes independent",
    }


def core_record(name: str, block: Matroid, core: Relation, kind: str) -> dict[str, Any]:
    """Trail core or rerouting system inside the valid splits of a block."""
    if kind not in ("self-dual", "trail", "rerouting"):
        raise ValueError("kind is 'self-dual', 'trail' or 'rerouting'")
    if not core <= valid_splits(block):
        raise ValueError("the core is not contained in the valid splits")
    return {
        **matroid_record(block),
        "object": name,
        "kind": kind,
        "core_bases": sorted(members(x) for x in core),
    }


def write(path: str | Path, record: dict[str, Any]) -> None:
    """Write a record with sorted keys."""
    Path(path).write_text(json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n", encoding="utf-8")


def read_matroid(path: str | Path) -> Matroid:
    """Matroid from a JSON file with ``bases``, ``nonbases`` or ``circuit_hyperplanes``."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    n, r = data["ground_set"], data["rank"]
    if "bases" in data:
        return Matroid.from_bases(n, data["bases"])
    if "circuit_hyperplanes" in data:
        return Matroid.sparse_paving(n, r, data["circuit_hyperplanes"])
    from itertools import combinations

    missing = {frozenset(b) for b in data["nonbases"]}
    return Matroid.from_bases(n, (c for c in combinations(range(n), r) if frozenset(c) not in missing))
