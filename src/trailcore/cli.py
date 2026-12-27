"""Command line interface."""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

from . import __version__
from .certificates import obstruction_record, read_matroid
from .matroid import Matroid
from .named import named, names
from .status import koenig_status
from .weights import bin_packing_number, colour_exact, gadget, koenig_weights


def _matroid(text: str) -> Matroid:
    return read_matroid(text) if Path(text).suffix == ".json" else named(text)


def _status(args: argparse.Namespace) -> int:
    matroid = _matroid(args.matroid)
    result = koenig_status(matroid)
    print(f"{args.matroid}: rank {matroid.rank}, {matroid.ground} elements, {len(matroid.bases)} bases")
    print(f"Koenig property: {result.answer}")
    if result.methods:
        print("certified block minors:", ", ".join(f"{k}: {v}" for k, v in sorted(result.methods.items())))
    if result.pairing is not None:
        print("no valid split separates every pair of", " ".join(f"{{{a},{b}}}" for a, b in result.pairing))
    for block in result.critical:
        print(f"undecided block minor: rank {block.rank}, {len(block.bases)} bases")
    if args.certificate:
        if result.graph is None:
            print("no obstruction to write", file=sys.stderr)
            return 2
        record = obstruction_record(args.matroid, matroid, result.graph)
        Path(args.certificate).write_text(json.dumps(record, sort_keys=True) + "\n", encoding="utf-8")
        print("typed graph written to", args.certificate)
    return 0


def _weights(args: argparse.Namespace) -> int:
    weights = [Fraction(w) for w in args.weights]
    report = koenig_weights(weights)
    if report.koenig:
        print(f"every bipartite multigraph with these weights satisfies the Koenig equality (k = {report.k})")
        return 0
    assert report.pair is not None
    a, b = report.pair
    edges = gadget(a, b, args.colours)
    print(f"no Koenig theorem: the pair {a}, {b} violates the criterion")
    print(
        f"gadget: {len(edges)} edges, at most {bin_packing_number(edges)} bins at a vertex,",
        f"{args.colours}-colourable: {colour_exact(edges, args.colours) is not None}",
    )
    return 0


def _names(_: argparse.Namespace) -> int:
    for name in names():
        m = named(name)
        print(f"{name:6} rank {m.rank}  elements {m.ground:2}  bases {len(m.bases)}")
    return 0


def main(argv: list[str] | None = None) -> int:
    """Entry point."""
    parser = argparse.ArgumentParser(prog="trailcore", description="Koenig's edge-colouring theorem for matroids")
    parser.add_argument("--version", action="version", version=__version__)
    commands = parser.add_subparsers(dest="command", required=True)
    p = commands.add_parser("status", help="decide the Koenig property of a named matroid or a JSON file")
    p.add_argument("matroid")
    p.add_argument("--certificate", help="write the typed graph of a negative answer to this file")
    p.set_defaults(run=_status)
    p = commands.add_parser("weights", help="apply the criterion for bin-packing weights")
    p.add_argument("weights", nargs="+", help="rational weights such as 1/2 or 0.35")
    p.add_argument("--colours", type=int, default=2)
    p.set_defaults(run=_weights)
    p = commands.add_parser("names", help="list the named matroids")
    p.set_defaults(run=_names)
    args = parser.parse_args(argv)
    result: int = args.run(args)
    return result
