"""Exceptions.  Each carries a witness that can be checked by hand."""

from __future__ import annotations


class TrailcoreError(Exception):
    """Base class of all exceptions raised by the package."""


class NotAMatroid(TrailcoreError):
    """A family of sets violates the basis exchange axiom."""

    def __init__(self, message: str, witness: object = None) -> None:
        super().__init__(message)
        self.witness = witness


class NotABlock(TrailcoreError):
    """The ground set is not the disjoint union of two bases."""


class NotCoverable(TrailcoreError):
    """A star cannot be partitioned into the required number of independent sets."""

    def __init__(self, message: str, vertex: object = None) -> None:
        super().__init__(message)
        self.vertex = vertex


class NoTrail(TrailcoreError):
    """The trail algorithm found no trail; the relations are not trail cores."""


class Undecided(TrailcoreError):
    """A search ended without a decision; ``parameters`` states its scope."""

    def __init__(self, message: str, parameters: dict[str, object] | None = None) -> None:
        super().__init__(message)
        self.parameters = parameters or {}
