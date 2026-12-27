import pytest

from trailcore import (
    Gluing,
    NoTrail,
    ReroutingSystem,
    colour_by_rerouting,
    largest_rerouting_system,
    named,
    valid_splits,
)
from trailcore import rerouting as module
from trailcore.bits import transversals
from trailcore.cores import is_self_dual_family
from trailcore.named import x10_core


def closed_gluing(rng, relation, n, copies):
    ports = [(v, p) for v in range(copies) for p in range(n)]
    rng.shuffle(ports)
    return Gluing.copies(relation, n, copies, list(zip(ports[::2], ports[1::2], strict=True)))


def test_shortcuts():
    word = ((0, 0), (1, 1), (2, 2))
    assert sorted(module.shortcuts(word)) == sorted([((0, 2),), ((0, 0), (1, 2)), ((0, 1), (2, 2))])
    assert module.shortcuts(((0, 0),)) == []


def test_negative_cases_have_no_system():
    for name in ("M(K4)", "J", "F1"):
        m = named(name)
        assert largest_rerouting_system(valid_splits(m), m.ground) is None


def test_trail_cores_are_rerouting_systems():
    # rank three: a family is a trail core exactly when it is self-dual; all 41 of them must pass
    half = [x for x in range(64) if x.bit_count() == 3 and x & 1]
    seen = 0
    for choice in range(1, 1 << 10):
        family = frozenset(y for i, x in enumerate(half) if choice >> i & 1 for y in (x, 63 ^ x))
        if is_self_dual_family(family, 6):
            seen += 1
            assert largest_rerouting_system(family, 6) == family
    assert seen == 41
    cube = frozenset(transversals(((0, 1), (2, 3), (4, 5), (6, 7))))
    assert largest_rerouting_system(cube, 8) == cube


@pytest.mark.parametrize("name", ["B10", "B11", "B12", "X10"])
def test_random_gluings_are_coloured(rng, name, monkeypatch):
    relation = valid_splits(named(name))
    system = ReroutingSystem(relation, 10)
    repairs = 0
    original = ReroutingSystem.repair

    def counted(self, x, word):
        nonlocal repairs
        plan = original(self, x, word)
        repairs += plan is not None
        return plan

    monkeypatch.setattr(ReroutingSystem, "repair", counted)
    for _ in range(60):
        k = rng.choice([1, 1, 2, 2, 3, 6, 15])
        gluing = closed_gluing(rng, relation, 10, k)
        assert gluing.is_proper(colour_by_rerouting(gluing, [system] * k))
    assert repairs > 0


def test_mixed_gluing(rng):
    relation, core = valid_splits(named("B11")), x10_core()
    systems = [ReroutingSystem(relation, 10), ReroutingSystem(core, 10)]
    for _ in range(10):
        ports = [(v, p) for v in range(2) for p in range(10)]
        rng.shuffle(ports)
        gluing = Gluing((10, 10), (relation, core), tuple(zip(ports[::2], ports[1::2], strict=True)))
        assert gluing.is_proper(colour_by_rerouting(gluing, systems))


def test_a_family_that_is_no_system_is_reported(rng):
    relation = valid_splits(named("M(K4)"))
    with pytest.raises(NoTrail):
        for _ in range(50):
            colour_by_rerouting(closed_gluing(rng, relation, 6, 1), [ReroutingSystem(relation, 6)])
