"""The Python examples in the documentation run without errors."""

import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent


@pytest.mark.parametrize("name", ["README.md", "docs/tutorial.md"])
def test_examples_run(name):
    blocks = re.findall(r"```python\n(.*?)```", (ROOT / name).read_text(encoding="utf-8"), re.S)
    assert blocks
    namespace: dict[str, object] = {}
    for block in blocks:
        exec(compile(block, name, "exec"), namespace)


def test_stated_values():
    namespace: dict[str, object] = {}
    blocks = re.findall(r"```python\n(.*?)```", (ROOT / "docs/tutorial.md").read_text(encoding="utf-8"), re.S)
    checked = 0
    for block in blocks:
        for line in block.splitlines():
            code, _, comment = line.partition("  #")
            value = re.match(r"\s*('\w+'|True|False|None|\d+)\b", comment)
            if value and "=" not in code.replace("==", "") and code.strip():
                exec(compile(block, "tutorial", "exec"), namespace)
                assert eval(code, namespace) == eval(value.group(1)), line
                checked += 1
    assert checked >= 6
