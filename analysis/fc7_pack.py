"""Packed interval literals for the FC7 generators (FC/KLit.lean `Q4`, base 2^200; FC/KDotP.lean `ir`, `vOK`)."""
from __future__ import annotations


def _pk(ds: list[int]) -> int:
    x = 0
    for d in reversed(ds):
        assert 0 <= d < 2 ** 90, d
        x = (x << 200) | d
    return x


def q4(v: list, rev: bool = False) -> str:
    """a packed interval vector; `rev` stores it reversed (read by `ir`)."""
    w = list(reversed(v)) if rev else list(v)
    parts = [[max(a, 0) for a, _ in w], [max(-a, 0) for a, _ in w], [max(b, 0) for _, b in w], [max(-b, 0) for _, b in w]]
    return "(" + ", ".join(f"0x{_pk(p):x}" for p in parts) + ")"


def QL(vs: list, rev: bool = False) -> str:
    return "[" + ", ".join(q4(v, rev) for v in vs) + "]"


def mask(v: list) -> int:
    """bit k set iff entry k straddles 0."""
    return sum(1 << k for k, (a, b) in enumerate(v) if a < 0 < b)


def ML(vs: list) -> str:
    return "[" + ", ".join(str(mask(v)) for v in vs) + "]"
