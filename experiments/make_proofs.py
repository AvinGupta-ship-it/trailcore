"""Produce the proofs in data/proofs with an external solver that writes LRAT proofs (CaDiCaL 2.0 or later).

usage: python make_proofs.py PATH_TO_CADICAL [STATEMENT ...]

The solver's proof is trimmed to the lemmas needed for the empty clause, renumbered and compressed.  The solver and this
script need not be trusted: check/verify_unsat.py verifies the result.
"""

from __future__ import annotations

import lzma
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "check"))
from formulas import STATEMENTS  # noqa: E402
from verify_unsat import check  # noqa: E402


def trimmed(path: Path, originals: int) -> list[str]:
    lemmas: dict[int, tuple[list[int], list[int]]] = {}
    last = 0
    with path.open(encoding="ascii") as lines:
        for line in lines:
            words = line.split()
            if len(words) > 1 and words[1] == "d":
                continue
            numbers = list(map(int, words))
            end = numbers.index(0, 1)
            lemmas[numbers[0]] = (numbers[1:end], numbers[end + 1 : -1])
            last = numbers[0]
            if end == 1:
                break
    needed, stack = set(), [last]
    while stack:
        name = stack.pop()
        if name in needed or name not in lemmas:
            continue
        needed.add(name)
        stack += lemmas[name][1]
    number = {name: originals + i for i, name in enumerate(sorted(needed), 1)}
    out = []
    for name in sorted(needed):
        literals, hints = lemmas[name]
        out.append(" ".join(map(str, [number[name], *literals, 0, *(number.get(h, h) for h in hints), 0])))
    return out


def main() -> None:
    solver, chosen = sys.argv[1], sys.argv[2:] or list(STATEMENTS)
    target = ROOT / "data" / "proofs"
    target.mkdir(exist_ok=True)
    for name in chosen:
        generate, arguments, _ = STATEMENTS[name]
        clauses = generate(*arguments)
        top = max(abs(v) for c in clauses for v in c)
        with tempfile.TemporaryDirectory() as work:
            formula, proof = Path(work) / "f.cnf", Path(work) / "f.lrat"
            with formula.open("w", encoding="ascii") as out:
                out.write(f"p cnf {top} {len(clauses)}\n")
                out.writelines(" ".join(map(str, c)) + " 0\n" for c in clauses)
            result = subprocess.run(
                [solver, "-q", "--lrat", "--no-binary", formula, proof], capture_output=True, text=True, check=False
            )
            if result.returncode != 20:
                raise SystemExit(f"{name}: the solver did not report unsatisfiability")
            lines = trimmed(proof, len(clauses))
        check(clauses, lines)
        with lzma.open(target / f"{name}.lrat.xz", "wt", encoding="ascii", preset=9) as out:
            out.write("\n".join(lines) + "\n")
        print(
            name, len(clauses), "clauses", len(lines), "lemmas", (target / f"{name}.lrat.xz").stat().st_size, "bytes", flush=True
        )


if __name__ == "__main__":
    main()
