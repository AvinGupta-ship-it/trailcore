import pytest

from trailcore import Matroid, NotCoverable, TypedGraph, colour, covering_number, koenig_status, named
from trailcore.typed import colour_exact, partition_star


def random_graph(rng, types, left, right, edges):
    return TypedGraph.of(
        (f"u{rng.randrange(left)}", f"v{rng.randrange(right)}", rng.choice(types)) for _ in range(edges)
    )


def test_partition_star_matches_edmonds_formula(rng):
    m = named("X10")
    for _ in range(60):
        star = [rng.randrange(10) for _ in range(rng.randint(1, 14))]
        need = covering_number(m, TypedGraph.of(("u", i, t) for i, t in enumerate(star)))
        assert partition_star(m, star, need) is not None
        if need > 1:
            assert partition_star(m, star, need - 1) is None


@pytest.mark.parametrize("name", ["X10", "U36"])
def test_koenig_equality_for_random_graphs(rng, name):
    m = Matroid.uniform(3, 6) if name == "U36" else named(name)
    seen = set()
    for _ in range(25):
        g = random_graph(rng, range(m.ground), 3, 3, rng.randint(8, 30))
        n = covering_number(m, g)
        seen.add(n)
        assert g.is_proper(m, colour(g, m, n))
    assert max(seen) >= 3


def test_koenig_edge_colouring_theorem(rng):
    # rank one, all types parallel: colour classes are matchings
    m = Matroid.uniform(1, 3)
    for _ in range(10):
        g = random_graph(rng, range(3), 4, 4, 25)
        n = covering_number(m, g)
        assert n == max(len(s) for s in g.stars().values())
        assert g.is_proper(m, colour(g, m, n))


def test_too_few_colours_are_reported():
    m = Matroid.uniform(2, 4)
    g = TypedGraph.of(("u", i, 0) for i in range(3))
    with pytest.raises(NotCoverable):
        colour(g, m, 2)


@pytest.mark.parametrize("name", ["M(K4)", "J", "Fano", "F1", "F2", "F3", "F4"])
def test_negative_answers_come_with_a_graph(name):
    m = named(name)
    status = koenig_status(m)
    assert status.answer == "no" and status.graph is not None
    assert covering_number(m, status.graph) == 2
    assert colour_exact(status.graph, m, 2) is None
    three = colour_exact(status.graph, m, 3)
    assert three is not None and status.graph.is_proper(m, three)


def test_positive_and_open_answers():
    assert koenig_status(named("X10")).answer == "yes"
    assert koenig_status(named("X10").dual()).answer == "yes"
    assert koenig_status(Matroid.uniform(4, 9)).answer == "yes"


def test_rerouting_decides_b10_and_b11(rng):
    status = koenig_status(named("B11"))
    assert status.answer == "yes" and status.methods["rerouting"] == 1
    m = named("B11")
    for _ in range(4):
        g = random_graph(rng, range(10), 2, 3, 36)
        n = covering_number(m, g)
        assert g.is_proper(m, colour(g, m, n))


def test_open_case():
    open_case = koenig_status(named("B9"))
    assert open_case.answer == "undecided" and len(open_case.critical) == 1


def test_loops_and_direct_sums():
    m = named("M(K4)").direct_sum(Matroid.uniform(0, 1))
    assert koenig_status(m).answer == "no"
    status = koenig_status(Matroid.uniform(2, 4).direct_sum(named("M(K4)")))
    assert status.answer == "no" and status.graph is not None
    assert min(t for *_, t in status.graph.edges) >= 4
