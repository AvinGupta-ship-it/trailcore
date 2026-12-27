"""Shared helpers of the experiment scripts: kernels, relation files and result files."""

from __future__ import annotations

import json
import subprocess
from collections.abc import Iterable
from pathlib import Path
from typing import Any

from trailcore import named, valid_splits
from trailcore.blocks import Relation
from trailcore.configurations import irreducible_self_links
from trailcore.named import CRITICAL

ROOT = Path(__file__).resolve().parent
NATIVE = ROOT / "native"
BIN = NATIVE / "bin"
DATA = ROOT.parent / "data"
WORK = ROOT / "work"


def kernel(name: str) -> Path:
    """Compile a C++ kernel if needed and return the path of the binary."""
    source, target = NATIVE / f"{name}.cpp", BIN / name
    if not target.exists() or target.stat().st_mtime < source.stat().st_mtime:
        BIN.mkdir(exist_ok=True)
        subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", "-o", target, source], check=True)
    return target


def run(name: str, *args: object, stdin: Any = None) -> str:
    """Run a kernel and return its standard output."""
    command = [str(kernel(name)), *map(str, args)]
    return subprocess.run(command, check=True, capture_output=True, text=True, stdin=stdin, cwd=WORK).stdout


def save(name: str, record: dict[str, Any]) -> None:
    """Write a result record to the data directory."""
    DATA.mkdir(exist_ok=True)
    (DATA / f"{name}.json").write_text(json.dumps(record, indent=1, sort_keys=True) + "\n", encoding="utf-8")


def critical_types() -> dict[str, tuple[int, Relation]]:
    """The relations B1-B11 and their contractions along one self-link that contain no pairing cube.  B12, which has the
    Koenig property, is not treated."""
    types: dict[str, tuple[int, Relation]] = {}
    for name in CRITICAL[:11]:
        relation = valid_splits(named(name))
        types[name] = (10, relation)
        for (a, b), rest in irreducible_self_links(relation, 10).values():
            types[f"{name}/{a}{b}"] = (8, rest)
    return types


def write_types(types: dict[str, tuple[int, Relation]]) -> Path:
    """Relation file read by the kernels."""
    WORK.mkdir(exist_ok=True)
    path = WORK / "types.txt"
    lines = [f"{k} {n} {len(r)} " + " ".join(map(str, sorted(r))) for k, (n, r) in types.items()]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def automorphisms(relation: Iterable[int], n: int) -> list[tuple[int, ...]]:
    """Permutations of the ports that preserve the relation."""
    rel = frozenset(relation)
    degree = [[sum(1 for x in rel if x >> i & 1 and x >> j & 1) for j in range(n)] for i in range(n)]
    out: list[tuple[int, ...]] = []

    def extend(p: tuple[int, ...]) -> None:
        k = len(p)
        if k == n:
            if all(sum((x >> i & 1) << p[i] for i in range(n)) in rel for x in rel):
                out.append(p)
            return
        for q in range(n):
            if q not in p and degree[k][k] == degree[q][q] and all(degree[i][k] == degree[p[i]][q] for i in range(k)):
                extend((*p, q))

    extend(())
    return out
