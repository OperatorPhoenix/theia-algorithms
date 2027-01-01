"""Strict 16-class B4 dimensional, type, and exact-dyadic admission for `theia-algorithms`.

Zero bare `assert`s (`-I -P -B -O`-safe), zero `.limit_denominator`, zero `bool` coercion.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
import math
from typing import Any

import numpy as np


class AlgorithmsRefusal(ValueError):
    """Fail-closed domain, dimensional, or contract refusal raised by `theia_algorithms`."""

    def __init__(self, code: str, message: str) -> None:
        self.code = str(code)
        self.message = str(message)
        super().__init__(f"THEIA-ALGO[{self.code}]: {self.message}")


def algo_check(cond: bool, code: str, message: str) -> None:
    if not bool(cond):
        raise AlgorithmsRefusal(code, message)


def require_int_strict(
    v: Any,
    name: str,
    *,
    min_val: int | None = None,
    max_val: int | None = None,
) -> int:
    """Strictly require an integer scalar (refuses `bool`, `np.bool_`, `float`, `Fraction`, `str`)."""
    if isinstance(v, (bool, np.bool_)):
        raise AlgorithmsRefusal("TYPE-BOOL", f"{name} refuses bool input {v!r}")
    if isinstance(v, (int, np.integer)):
        iv = int(v)
    else:
        raise AlgorithmsRefusal("TYPE-INT", f"{name} requires exact int, got {type(v).__name__}: {v!r}")
    if min_val is not None and iv < min_val:
        raise AlgorithmsRefusal("RANGE-LOW", f"{name}={iv} < min_val={min_val}")
    if max_val is not None and iv > max_val:
        raise AlgorithmsRefusal("RANGE-HIGH", f"{name}={iv} > max_val={max_val}")
    return iv


def require_exact_fraction(v: Any, name: str) -> Fraction:
    """Convert numeric scalar to exact dyadic `Fraction` (zero `.limit_denominator`, refuses `bool`/`NaN`/`Inf`/`str`)."""
    if isinstance(v, (bool, np.bool_)):
        raise AlgorithmsRefusal("TYPE-BOOL", f"{name} refuses bool input {v!r}")
    if isinstance(v, Fraction):
        return v
    if isinstance(v, (int, np.integer)):
        return Fraction(int(v), 1)
    if isinstance(v, (float, np.floating)):
        fv = float(v)
        if not math.isfinite(fv):
            raise AlgorithmsRefusal("NONFINITE", f"{name} refuses non-finite float {v!r}")
        return Fraction(*fv.as_integer_ratio())
    raise AlgorithmsRefusal("TYPE-SCALAR", f"{name} requires exact real scalar, got {type(v).__name__}: {v!r}")


def require_nonneg_fraction(v: Any, name: str) -> Fraction:
    q = require_exact_fraction(v, name)
    if q < 0:
        raise AlgorithmsRefusal("RANGE-NEG", f"{name}={q} must be >= 0")
    return q


def require_pos_fraction(v: Any, name: str) -> Fraction:
    q = require_exact_fraction(v, name)
    if q <= 0:
        raise AlgorithmsRefusal("RANGE-NONPOS", f"{name}={q} must be > 0")
    return q


def _is_sequence_not_str(obj: Any) -> bool:
    if isinstance(obj, (str, bytes, bytearray, Mapping)):
        return False
    return isinstance(obj, (Sequence, np.ndarray))


def require_vector_1d(
    vec: Any,
    name: str,
    *,
    expected_len: int | None = None,
    min_len: int = 1,
    nonneg: bool = False,
) -> tuple[Fraction, ...]:
    """Strictly admit a 1D sequence of exact rational scalars (refuses `str`, `bytes`, 2D arrays, `bool`, `NaN`)."""
    if not _is_sequence_not_str(vec):
        raise AlgorithmsRefusal("SHAPE-1D", f"{name} must be a 1D sequence, got {type(vec).__name__}")
    if isinstance(vec, np.ndarray):
        if vec.ndim != 1:
            raise AlgorithmsRefusal("SHAPE-NDIM", f"{name} must be 1D, got shape {vec.shape}")
        if vec.dtype == np.bool_:
            raise AlgorithmsRefusal("TYPE-BOOL", f"{name} refuses bool ndarray")
        items = list(vec)
    else:
        items = list(vec)
    if len(items) < min_len:
        raise AlgorithmsRefusal("SHAPE-EMPTY", f"{name} length {len(items)} < {min_len}")
    if expected_len is not None and len(items) != expected_len:
        raise AlgorithmsRefusal("SHAPE-LEN", f"{name} length {len(items)} != expected {expected_len}")
    out: list[Fraction] = []
    for idx, x in enumerate(items):
        if isinstance(x, (Sequence, np.ndarray)) and not isinstance(x, (str, bytes)):
            raise AlgorithmsRefusal("SHAPE-NESTED", f"{name}[{idx}] must be scalar, got nested sequence")
        q = require_nonneg_fraction(x, f"{name}[{idx}]") if nonneg else require_exact_fraction(x, f"{name}[{idx}]")
        out.append(q)
    return tuple(out)


def require_matrix_2d(
    mat: Any,
    name: str,
    *,
    expected_rows: int | None = None,
    expected_cols: int | None = None,
    min_rows: int = 1,
    min_cols: int = 1,
) -> tuple[tuple[Fraction, ...], ...]:
    """Strictly admit a non-ragged 2D matrix of exact rational scalars."""
    if not _is_sequence_not_str(mat):
        raise AlgorithmsRefusal("SHAPE-2D", f"{name} must be a 2D sequence, got {type(mat).__name__}")
    if isinstance(mat, np.ndarray):
        if mat.ndim != 2:
            raise AlgorithmsRefusal("SHAPE-NDIM", f"{name} must be 2D, got shape {mat.shape}")
        if mat.dtype == np.bool_:
            raise AlgorithmsRefusal("TYPE-BOOL", f"{name} refuses bool ndarray")
        rows_raw = list(mat)
    else:
        rows_raw = list(mat)
    if len(rows_raw) < min_rows:
        raise AlgorithmsRefusal("SHAPE-EMPTY", f"{name} rows {len(rows_raw)} < {min_rows}")
    if expected_rows is not None and len(rows_raw) != expected_rows:
        raise AlgorithmsRefusal("SHAPE-ROWS", f"{name} rows {len(rows_raw)} != expected {expected_rows}")
    out: list[tuple[Fraction, ...]] = []
    col_n: int | None = expected_cols
    for r_idx, row in enumerate(rows_raw):
        v = require_vector_1d(row, f"{name}[{r_idx}]", expected_len=col_n, min_len=min_cols)
        if col_n is None:
            col_n = len(v)
        out.append(v)
    return tuple(out)


__all__ = [
    "AlgorithmsRefusal",
    "algo_check",
    "require_int_strict",
    "require_exact_fraction",
    "require_nonneg_fraction",
    "require_pos_fraction",
    "require_vector_1d",
    "require_matrix_2d",
]
