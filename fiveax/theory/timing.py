"""E5: escape-time formulas (Lean: Timing.lean)."""
from __future__ import annotations
import math


def linear_escape(theta: float, sigma0: float, g: float) -> float:
    return math.log(theta / sigma0) / g


def perturbed_interval(theta: float, sigma0: float, g: float, eps: float) -> tuple[float, float]:
    if eps * theta >= g:
        raise ValueError("need eps*theta < g")
    L = math.log(theta / sigma0)
    return L / (g + eps * theta), L / (g - eps * theta)


def ratios(gains: list[float]) -> list[float]:
    """Predicted (t_k - t_{k-1}) / (t_1 - t_0) = g_1 / g_k as sigma0 -> 0."""
    return [gains[0] / g for g in gains]
