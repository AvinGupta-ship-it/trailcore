"""Koenig's edge-colouring theorem under matroidal local constraints."""

from .blocks import (
    block_minors,
    invalid_pairing,
    is_base_orderable,
    is_sbro,
    is_strongly_base_orderable,
    reducing_pairing,
    valid_splits,
)
from .cores import CoreReport, self_dual_below, trail_core, verify_core
from .errors import NotABlock, NotAMatroid, NotCoverable, NoTrail, TrailcoreError, Undecided
from .gluing import Gluing, colour_by_sat, colour_by_trails, composite, count_colourings
from .matroid import Matroid
from .named import named, names
from .rerouting import ReroutingSystem, colour_by_rerouting, largest_rerouting_system
from .status import KoenigStatus, certificate_of_block, has_minor, koenig_status
from .typed import TypedGraph, colour, covering_number
from .weights import WeightReport, koenig_weights

__version__ = "0.1.0"

__all__ = [
    "CoreReport",
    "Gluing",
    "KoenigStatus",
    "Matroid",
    "NoTrail",
    "NotABlock",
    "NotAMatroid",
    "NotCoverable",
    "ReroutingSystem",
    "TrailcoreError",
    "TypedGraph",
    "Undecided",
    "WeightReport",
    "block_minors",
    "certificate_of_block",
    "colour",
    "colour_by_rerouting",
    "colour_by_sat",
    "colour_by_trails",
    "composite",
    "count_colourings",
    "covering_number",
    "has_minor",
    "invalid_pairing",
    "is_base_orderable",
    "is_sbro",
    "is_strongly_base_orderable",
    "koenig_status",
    "koenig_weights",
    "largest_rerouting_system",
    "named",
    "names",
    "reducing_pairing",
    "self_dual_below",
    "trail_core",
    "valid_splits",
    "verify_core",
]
