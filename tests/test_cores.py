import random

from trailcore import named, self_dual_below, trail_core, valid_splits, verify_core
from trailcore.bits import mask, transversals
from trailcore.cores import is_self_dual_family, self_dual_below_relation, trail_core_of_relation
from trailcore.named import x10_core


def test_x10_core():
    splits, core = valid_splits(named("X10")), x10_core()
    report = verify_core(splits, core, 5)
    assert report.is_core and report.sequences_checked > 0
    assert is_self_dual_family(core, 10)
    assert len(core) == 168


def test_corrupted_cores_are_rejected():
    splits, core = valid_splits(named("X10")), x10_core()
    x = min(core)
    assert verify_core(splits, core - {x}, 5).reason == "not closed under complement"
    assert not verify_core(splits, core - {x, 1023 ^ x}, 5).is_core
    outside = min(set(valid_splits(named("B11"))) - splits)
    assert verify_core(splits, core | {outside, 1023 ^ outside}, 5).reason == "not a valid split"
    assert verify_core(splits, frozenset(), 5).reason == "empty"


def test_searches_agree_with_theory():
    found = self_dual_below(named("X10"))
    assert found is not None and is_self_dual_family(found.bases, 10)
    for name in ("M(K4)", "J"):
        assert self_dual_below(named(name)) is None
        assert trail_core(named(name)) is None


def test_exhaustive_trail_cores_in_rank_three():
    # every complement-closed family of 3-subsets of a 6-set: trail cores are the 41 self-dual families
    half = [x for x in range(64) if x.bit_count() == 3 and x & 1]
    everything = frozenset(half) | {63 ^ x for x in half}
    count = 0
    for choice in range(1, 1 << 10):
        chosen = [half[i] for i in range(10) if choice >> i & 1]
        family = frozenset(chosen) | {63 ^ x for x in chosen}
        is_core = verify_core(everything, family, 3).is_core
        assert is_core == is_self_dual_family(family, 6)
        count += is_core
    assert count == 41


def test_cube_is_a_core():
    cube = frozenset(transversals(((0, 1), (2, 3), (4, 5), (6, 7))))
    assert verify_core(cube, cube, 4).is_core
    assert self_dual_below_relation(cube, 8) == cube == trail_core_of_relation(cube, 8)


def test_random_relations_searches_are_consistent():
    rng = random.Random(5)
    half = [x for x in range(256) if x.bit_count() == 4 and x & 1]
    for _ in range(15):
        chosen = rng.sample(half, 24)
        relation = frozenset(chosen) | {255 ^ x for x in chosen}
        small = self_dual_below_relation(relation, 8)
        core = trail_core_of_relation(relation, 8)
        if small is not None:
            assert small <= relation and core is not None
        if core is not None:
            assert verify_core(relation, core, 4).is_core
    assert mask([0, 1]) == 3
