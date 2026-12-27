PYTHON ?= python3
CADICAL ?= cadical
CERT = data/certificates

.PHONY: check test lint lean experiments critical quick paper dist manifest clean

check:
	$(PYTHON) check/verify_obstruction.py $(CERT)/*_obstruction.json
	$(PYTHON) check/verify_core.py $(CERT)/X10_core.json
	$(PYTHON) check/verify_rerouting.py $(CERT)/*_rerouting.json
	$(PYTHON) check/verify_rank5.py src/trailcore/data/named.json
	$(PYTHON) check/verify_unsat.py data/proofs

test:
	$(PYTHON) -m pytest -q

lean:
	cd lean && lake exe cache get && LEAN_NUM_THREADS=$${LEAN_NUM_THREADS:-1} lake build

lint:
	ruff format --check .
	ruff check .
	$(PYTHON) -m mypy

quick:
	cd experiments && $(PYTHON) checks_theory.py nonmatroids gadgets relations separated
	cd experiments && $(PYTHON) e08_cores_are_matroids.py
	cd experiments && $(PYTHON) e06_rank5_failures.py
	cd experiments && $(PYTHON) e09_integer_systems.py

experiments: quick
	cd experiments && $(PYTHON) checks_theory.py orderability critical weights
	cd experiments && $(PYTHON) e01_e02_classification.py
	cd experiments && $(PYTHON) e03_critical.py
	cd experiments && $(PYTHON) e03_explicit.py
	cd experiments && $(PYTHON) e04_x10_uniqueness.py
	cd experiments && $(PYTHON) e05_self_dual.py
	cd experiments && $(PYTHON) e07_principal_extensions.py

critical:
	cd experiments && $(PYTHON) e10_critical_blocks.py $(CADICAL)

paper:
	cd paper && for f in koenig_matroids integer_systems application_note research_summary; do \
	  latexmk -pdf -interaction=nonstopmode -halt-on-error $$f.tex || exit 1; done

dist:
	$(PYTHON) -m build

manifest:
	git ls-files | grep -v '^MANIFEST.sha256$$' | sort | xargs sha256sum > MANIFEST.sha256

clean:
	rm -rf build dist experiments/work experiments/native/bin .pytest_cache .mypy_cache .ruff_cache
	cd paper && latexmk -C
