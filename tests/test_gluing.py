import random

import pytest

from trailcore import Gluing, NoTrail, colour_by_sat, colour_by_trails, count_colourings, named, valid_splits
from trailcore.bits import transversals
from trailcore.gluing import composite
from trailcore.named import x10_core


def random_links(rng, copies, ports, closed=True):
    free = [(v, p) for v in range(copies) for p in range(ports)]
    rng.shuffle(free)
    if not closed:
        free = free[: 2 * rng.randint(0, len(free) // 2)]
    return tuple(zip(free[::2], free[1::2], strict=True))


def test_trail_algorithm_colours_x10_gluings(rng):
    relation, core = valid_splits(named("X10")), x10_core()
    for _ in range(40):
        k = rng.choice([1, 2, 3, 7])
        gluing = Gluing.copies(relation, 10, k, random_links(rng, k, 10, closed=False))
        red = colour_by_trails(gluing, [core] * k)
        assert gluing.is_proper(red)


def test_three_methods_agree(rng):
    relation = valid_splits(named("M(K4)"))
    outcomes = set()
    for _ in range(60):
        k = rng.choice([1, 2, 3])
        gluing = Gluing.copies(relation, 6, k, random_links(rng, k, 6))
        number, red = count_colourings(gluing), colour_by_sat(gluing)
        assert (number > 0) == (red is not None)
        if red is not None:
            assert gluing.is_proper(red)
        outcomes.add(number > 0)
    assert outcomes == {True, False}
    cube = frozenset(transversals(((0, 1), (2, 3), (4, 5))))
    for _ in range(30):
        k = rng.choice([1, 2, 3])
        gluing = Gluing.copies(cube, 6, k, random_links(rng, k, 6))
        assert gluing.is_proper(colour_by_trails(gluing, [cube] * k)) and count_colourings(gluing) > 0


def test_a_family_that_is_not_a_core_is_reported(rng):
    relation = valid_splits(named("M(K4)"))
    with pytest.raises(NoTrail):
        for _ in range(50):
            colour_by_trails(Gluing.copies(relation, 6, 1, random_links(rng, 1, 6)), [relation])


def test_composite_matches_count():
    relation = valid_splits(named("M(K4)"))
    gluing = Gluing.copies(relation, 6, 2, [((0, 0), (1, 0)), ((0, 1), (1, 3)), ((0, 2), (0, 3))])
    free, rel = composite(gluing)
    assert len(free) == 6
    closed = 0
    for x in rel:
        fixed = [sum((x >> i & 1) << p for i, (v, p) in enumerate(free) if v == w) for w in range(2)]
        mask = [sum(1 << p for v, p in free if v == w) for w in range(2)]
        limited = [frozenset(y for y in relation if y & mask[w] == fixed[w]) for w in range(2)]
        closed += sum(
            all((a[v] >> p ^ a[w] >> q) & 1 for (v, p), (w, q) in gluing.links)
            for a in ((s, t) for s in limited[0] for t in limited[1])
        )
    assert closed == count_colourings(gluing)


def test_input_validation():
    relation = valid_splits(named("M(K4)"))
    with pytest.raises(ValueError):
        Gluing.copies(relation, 6, 1, [((0, 0), (0, 6))])
    with pytest.raises(ValueError):
        Gluing.copies(relation, 6, 1, [((0, 0), (0, 1)), ((0, 1), (0, 2))])
    with pytest.raises(ValueError):
        Gluing.copies(list(relation)[:1], 6, 1, [])


def test_random_seed_is_fixed():
    assert random.Random(1).random() == random.Random(1).random()
