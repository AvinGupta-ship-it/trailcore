# Certificates

Certificates are UTF-8 JSON files with sorted keys. Ground sets are {0, ..., n-1}; sets are sorted lists. No certificate contains a floating-point number.

| File | Checker | What acceptance proves |
|---|---|---|
| `*_obstruction.json` | `check/verify_obstruction.py` | The listed bases form a matroid, every star of the typed graph is a union of two independent sets, and there is no proper 2-colouring. So the matroid does not have the Kőnig property. |
| `X10_core.json` | `check/verify_core.py` | The block contains the bases of an identically self-dual matroid, all its proper block minors have a universally valid pairing, and it has none itself. With Theorem 4 and Lemma 0.5: the Kőnig property holds and the matroid is not strongly base reorderable. |
| `B10_rerouting.json`, `B11_rerouting.json` | `check/verify_rerouting.py` | The listed family is a rerouting system inside the valid splits. With Theorem 13, every gluing of copies has a proper colouring. The Kőnig property of the matroid also needs the reducibility of the proper block minors, which `verify_rank5.py` checks. |
| `src/trailcore/data/named.json` | `check/verify_rank5.py` | F1–F4 and B1–B11 are matroids and excluded minors for strong base reorderability, with the stated base-orderability; F1–F4 have a universally invalid pairing and are connected; B1–B11 have none. |

The logical links between a certificate and a mathematical statement are the theorems named above. The checkers do not verify these theorems.

## Fields

- `ground_set`, `rank`, `bases`: the matroid. `nonbases` or `circuit_hyperplanes` may replace `bases` in input files for the command line.
- `core_bases`: the family of splits; `kind`: `self-dual`, `trail` or `rerouting`.
- `left_right_type_edges`: edges `[left, right, type]` of a typed graph; repeated entries are parallel edges.

## Trusted base

The checkers trust the Python interpreter and their own source, each under 200 lines. Statements that rest on the unsatisfiability of a formula are marked *solver-trusted* in `results.md`: no proof trace is stored for them. Exhaustive enumerations trust the enumeration programs; for each of them a second, independent program is listed in `results.md`.

`tests/test_checkers.py` runs every checker on the shipped files and on altered copies, which are rejected.
