"""Proofs of unsatisfiability: the smaller shipped proofs are accepted, altered ones are not."""

import lzma
import sys
from pathlib import Path

import pytest
from pysat.solvers import Cadical153

from trailcore import named, valid_splits
from trailcore.named import x10_core

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "check"))
from formulas import STATEMENTS, core_conditions, trail_core  # noqa: E402
from verify_unsat import check  # noqa: E402

SMALL = [name for name in STATEMENTS if name != "fifth_failure" and not name.startswith(("core_exchange_5", "core_exchange_6"))]


def proof(name):
    with lzma.open(ROOT / "data" / "proofs" / f"{name}.lrat.xz", "rt", encoding="ascii") as lines:
        return lines.read().splitlines()


def test_every_statement_has_a_proof():
    assert {f"{name}.lrat.xz" for name in STATEMENTS} == {p.name for p in (ROOT / "data" / "proofs").iterdir()}


@pytest.mark.parametrize("name", SMALL)
def test_shipped_proofs(name):
    generate, arguments, _ = STATEMENTS[name]
    assert check(generate(*arguments), proof(name)) > 0


def test_altered_proofs_are_rejected():
    clauses, lines = trail_core("B1"), proof("trail_core_B1")
    with pytest.raises(AssertionError):
        check(clauses, lines[:-1])
    with pytest.raises((AssertionError, KeyError)):
        check(clauses, lines[1:])
    with pytest.raises((AssertionError, KeyError)):
        check(clauses[:-1], lines)  # without the clause that the core is nonempty


def test_the_core_formula_is_satisfiable_for_x10():
    splits = valid_splits(named("X10"))
    clauses, var = core_conditions(splits, 5)
    core = x10_core()
    assert core <= splits
    with Cadical153(bootstrap_with=[*clauses, sorted(set(var.values()))]) as solver:
        assert solver.solve()
        assert solver.solve(assumptions=[v if x in core else -v for x, v in var.items()])
