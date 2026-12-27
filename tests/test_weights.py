from fractions import Fraction as F

import pytest

from trailcore.weights import (
    bin_packing_number,
    bins_needed,
    colour_by_groups,
    colour_exact,
    gadget,
    is_proper,
    is_two_type_polymatroid,
    koenig_edge_colouring,
    koenig_weights,
    profile,
)

FRACTIONS = sorted({F(p, q) for q in range(1, 13) for p in range(1, q + 1) if F(p, q) > F(1, 7)})
PAIRS = [(a, b) for a in FRACTIONS for b in FRACTIONS if a > b]


def test_criterion_equals_polymatroid_profiles():
    for a, b in PAIRS:
        assert koenig_weights([a, b]).koenig == is_two_type_polymatroid(profile(a, b))


def test_gadgets_for_all_profiles():
    done = set()
    for a, b in PAIRS:
        g = profile(a, b)
        if g in done:
            continue
        done.add(g)
        if koenig_weights([a, b]).koenig:
            with pytest.raises(ValueError):
                gadget(a, b)
            continue
        edges = gadget(a, b, 2)
        if len(edges) > 130:
            continue
        assert bin_packing_number(edges) == 2
        assert colour_exact(edges, 2) is None
    assert len(done) > 40


def test_example_with_thirteen_edges():
    edges = gadget(F(1), F(1, 2), 2)
    assert len(edges) == 13 and len({(0, u) for u, *_ in edges} | {(1, v) for _, v, _ in edges}) == 10
    assert bin_packing_number(edges) == 2
    assert colour_exact(edges, 2) is None
    three = colour_exact(edges, 3)
    assert three is not None and is_proper(edges, three)


def test_grouping_algorithm(rng):
    weights = [F(35, 100), F(3, 10), F(26, 100)]
    assert koenig_weights(weights).koenig
    for _ in range(20):
        edges = [(rng.randrange(4), rng.randrange(4), rng.choice(weights)) for _ in range(rng.randint(5, 40))]
        n = bin_packing_number(edges)
        assert is_proper(edges, colour_by_groups(edges, n))
        with pytest.raises(ValueError):
            colour_by_groups(edges, n - 1) if n > 1 else colour_by_groups([], 0)


def test_koenig_edge_colouring(rng):
    for _ in range(20):
        edges = [(rng.randrange(5), rng.randrange(5)) for _ in range(30)]
        n = max(sum(e[s] == v for e in edges) for s in (0, 1) for v in range(5))
        c = koenig_edge_colouring(edges, n)
        assert all(
            c[i] != c[j]
            for i in range(30)
            for j in range(i)
            if edges[i][0] == edges[j][0] or edges[i][1] == edges[j][1]
        )


def test_boundary_cases():
    assert koenig_weights([1]).koenig and koenig_weights([F(1, 2)]).koenig
    assert koenig_weights([F(1, 2), F(1, 2)]).k == 2
    assert not koenig_weights([1, F(1, 2)]).koenig
    assert koenig_weights([F(3, 5), F(2, 5)]).koenig  # exactly full bins
    assert not koenig_weights([F(3, 5), F(1, 5)]).koenig
    assert bins_needed([F(1, 2)] * 3) == 2 and bins_needed([]) == 0
    with pytest.raises(ValueError):
        koenig_weights([0])
    with pytest.raises(ValueError):
        koenig_weights([F(3, 2)])
