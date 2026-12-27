"""The reference implementation of reducible configurations against the compiled kernels."""

import shutil
import subprocess
from itertools import permutations
from pathlib import Path

import pytest

from trailcore import named, valid_splits
from trailcore.configurations import bijections, irreducible_self_links, pair_configuration, reducing_pairing_of

NATIVE = Path(__file__).resolve().parent.parent / "experiments" / "native"
needs_compiler = pytest.mark.skipif(shutil.which("g++") is None, reason="no C++ compiler")


def test_bijections():
    assert sum(1 for _ in bijections(5, 4, 2)) == 10 * 12


def test_self_links():
    counts = {name: len(irreducible_self_links(valid_splits(named(name)), 10)) for name in ("B1", "B2", "B10", "B11")}
    assert counts == {"B1": 1, "B2": 0, "B10": 1, "B11": 0}


def test_pairs_of_small_relations():
    # two copies of M(K4) joined by three links: some configurations are reducible, some are not
    relation = valid_splits(named("M(K4)"))
    results = {
        reducing_pairing_of(pair_configuration(relation, 6, relation, 6, b)) is not None for b in list(bijections(6, 6, 3))[::37]
    }
    assert results == {True, False}
    # joined by all six ports they always have a proper colouring
    assert all(
        reducing_pairing_of(pair_configuration(relation, 6, relation, 6, enumerate(p))) == () for p in permutations(range(6))
    )


@needs_compiler
def test_kernels_agree_with_the_reference(tmp_path, rng):
    for name in ("pairs", "explicit"):
        subprocess.run(["g++", "-O2", "-std=c++17", "-o", tmp_path / name, NATIVE / f"{name}.cpp"], check=True)
    relation = valid_splits(named("B1"))
    types = tmp_path / "types.txt"
    types.write_text(f"B1 10 {len(relation)} " + " ".join(map(str, sorted(relation))) + "\n", encoding="utf-8")
    out = subprocess.run(
        [tmp_path / "pairs", types, "B1", "B1", "4", "list"], check=True, capture_output=True, text=True
    ).stdout.split()
    assert out[out.index("irreducible") + 1] == "17"
    listed = out[out.index("irreducible") + 2 :]
    for item in listed[:3]:
        x, y = item.split("-")
        gluing = pair_configuration(relation, 10, relation, 10, [(int(a), int(b)) for a, b in zip(x, y, strict=True)])
        assert reducing_pairing_of(gluing) is None
    # random configurations with four links are almost always reducible, with five links always
    for t in (4, 5):
        for _ in range(4):
            a, b = rng.sample(range(10), t), rng.sample(range(10), t)
            gluing = pair_configuration(relation, 10, relation, 10, zip(a, b, strict=True))
            assert t == 4 or reducing_pairing_of(gluing) is not None
    total = subprocess.run([tmp_path / "explicit", types, "B1", "4"], check=True, capture_output=True, text=True).stdout
    assert "labelled configurations 1058400 irreducible 308" in total
