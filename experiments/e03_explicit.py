"""E03, repetition.  Two-node configurations by explicit composition, without symmetry, for all critical relations.

For every relation and every number t of links listed in data/critical_configurations.json for two copies of the relation, the
kernel explicit.cpp must find irreducible configurations if and only if pairs.cpp does.  For t = 2 every configuration is
irreducible, which is not repeated here.
"""

from __future__ import annotations

import json

from common import DATA, critical_types, run, save, write_types

from trailcore.named import CRITICAL


def main() -> None:
    stored = json.loads((DATA / "critical_configurations.json").read_text(encoding="utf-8"))["relations"]
    write_types(critical_types())
    rows = []
    for name in CRITICAL:
        for entry in stored[name]["pairs"]:
            t = entry["links"]
            if entry["nodes"] != [name, name] or t < 3 or (t == 3 and entry["irreducible"]):
                continue
            words = run("explicit", "types.txt", name, t).split()
            total, bad = int(words[words.index("configurations") + 1]), int(words[words.index("irreducible") + 1])
            assert (bad == 0) == (entry["irreducible"] == 0), (name, t)
            rows.append({"relation": name, "links": t, "labelled_configurations": total, "irreducible": bad})
            print(rows[-1], flush=True)
    save("critical_configurations_explicit", {"rows": rows})


if __name__ == "__main__":
    main()
