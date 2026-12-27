"""The standalone checkers accept the shipped certificates and reject altered ones."""

import json
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
CERTIFICATES = ROOT / "data" / "certificates"


def run(checker, path):
    return subprocess.run([sys.executable, ROOT / "check" / checker, path], capture_output=True, text=True, check=False)


def altered(tmp_path, name, change):
    data = json.loads((CERTIFICATES / name).read_text(encoding="utf-8"))
    change(data)
    path = tmp_path / name
    path.write_text(json.dumps(data), encoding="utf-8")
    return path


ALL = [
    *(("verify_obstruction.py", f"{n}_obstruction.json") for n in ("MK4", "J", "F1", "F2", "F3", "F4")),
    ("verify_core.py", "X10_core.json"),
    ("verify_rerouting.py", "B10_rerouting.json"),
    ("verify_rerouting.py", "B11_rerouting.json"),
    ("verify_rerouting.py", "B12_rerouting.json"),
]


@pytest.mark.parametrize(("checker", "name"), ALL)
def test_shipped_certificates(checker, name):
    result = run(checker, CERTIFICATES / name)
    assert result.returncode == 0 and "CERTIFICATE VERIFIED" in result.stdout


def drop_pair(data):
    core = data["core_bases"]
    full = set(range(data["ground_set"]))
    first = core[0]
    data["core_bases"] = [b for b in core if b != first and set(b) != full - set(first)]


def detach(data):
    """Give every edge at the central vertex its own right end, so that nothing links the ports."""
    for i, edge in enumerate(data["left_right_type_edges"]):
        if edge[0] == "L0":
            edge[1] = f"free{i}"


@pytest.mark.parametrize(
    ("checker", "name", "change"),
    [
        ("verify_core.py", "X10_core.json", lambda d: d["core_bases"].pop()),
        ("verify_core.py", "X10_core.json", drop_pair),
        ("verify_core.py", "X10_core.json", lambda d: d["bases"].pop(17)),
        ("verify_rerouting.py", "B11_rerouting.json", lambda d: d["core_bases"].pop()),
        ("verify_rerouting.py", "B11_rerouting.json", drop_pair),
        ("verify_rerouting.py", "B10_rerouting.json", lambda d: d["bases"].pop(3)),
        ("verify_obstruction.py", "MK4_obstruction.json", lambda d: d["left_right_type_edges"].pop(0)),
        ("verify_obstruction.py", "J_obstruction.json", lambda d: d["bases"].pop(5)),
        ("verify_obstruction.py", "F1_obstruction.json", detach),
        ("verify_obstruction.py", "F1_obstruction.json", lambda d: d["bases"].pop(9)),
    ],
)
def test_altered_certificates_are_rejected(tmp_path, checker, name, change):
    assert run(checker, altered(tmp_path, name, change)).returncode != 0


def test_a_colourable_relation_is_not_certified_as_rerouting(tmp_path):
    from trailcore import named, valid_splits
    from trailcore.certificates import core_record, write

    block = named("B9")
    path = tmp_path / "B9.json"
    write(path, core_record("B9", block, valid_splits(block), "rerouting"))
    assert run("verify_rerouting.py", path).returncode != 0
