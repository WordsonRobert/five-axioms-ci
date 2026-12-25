"""FC2 float twin of E (explain/FC_PREREG.md §3-4). Generic part: given, for each query (n, i), a mechanism attention row, sound intervals
for (net score - mechanism score) per key, value projections with uncertainty, a query-leak term and LN_f quantities, return a sound upper
bound E(c, i) on the centred l-inf logit gap |cgap(net, mech)| (exact arithmetic; the float version is a prototype, the outward-rounded
rational version is fiveax/fc/twin_rat.py).

Derivation (x = net final residual, y = mechanism final residual, D = x - y, r_t = P(g_f * Uc_t), m_t = r_t.y / sigma_y):
  cgap_t = r_t.D / sigma_x + m_t (sigma_y / sigma_x - 1),   |sigma_x - sigma_y| <= ||P D|| / sqrt(d).
  r_t.D = r_t.(query leak) + sum_j a_j r_t.V_j - sum_j a'_j r_t.V'_j  with r_t.V_j in [vhat_j - eta_j, vhat_j + eta_j], r_t.V'_j = vhat_j
  (rung R0: V' = read-off values) or also uncertain (rungs with exact values: pass eta' = eta).
Attention a lies in the closed-form box from the score intervals; the bilinear terms are bounded by greedy LPs over box ∩ simplex."""
from __future__ import annotations
from typing import Any
import numpy as np


def att_box(sm: Any, dlo: Any, dhi: Any, mask: Any) -> tuple[Any, Any]:
    """closed-form box for a = softmax(sm + delta), delta in [dlo, dhi] (all [..., T]); masked keys get [0, 0]."""
    mx = np.where(mask, sm + dhi, -np.inf).max(-1, keepdims=True)
    Alo = np.where(mask, np.exp(sm + dlo - mx), 0.0); Ahi = np.where(mask, np.exp(sm + dhi - mx), 0.0)
    Slo, Shi = Alo.sum(-1, keepdims=True), Ahi.sum(-1, keepdims=True)
    hi = np.where(mask, Ahi / (Ahi + Slo - Alo), 0.0); lo = np.where(mask, Alo / (Alo + Shi - Ahi), 0.0)
    return np.clip(lo, 0, 1), np.clip(hi, 0, 1)


def lp_max(v: Any, lo: Any, hi: Any) -> Any:
    """max sum_j a_j v_j over lo <= a <= hi, sum a = 1 (v [..., T, K]; lo, hi [..., T]). Greedy by descending v."""
    o = np.argsort(-v, axis=-2)
    vs = np.take_along_axis(v, o, -2); los = np.take_along_axis(np.broadcast_to(lo[..., None], v.shape), o, -2)
    cap = np.take_along_axis(np.broadcast_to((hi - lo)[..., None], v.shape), o, -2)
    slack = 1.0 - lo.sum(-1)[..., None, None]
    before = np.cumsum(cap, -2) - cap
    take = np.clip(slack - before, 0.0, cap)
    return ((los + take) * vs).sum(-2)


def bound(am: Any, dlo: Any, dhi: Any, sm: Any, mask: Any, vhat: Any, eta: Any, eta_mech: Any, qleak: Any, sig_y: Any, m: Any,
          nP_static: Any, nVdiff: Any, d: int, shared_values: bool = False) -> tuple[Any, dict[str, Any]]:
    """am, sm, dlo, dhi, mask [..., T]; vhat, eta, eta_mech [..., T, K]; qleak [..., K]; sig_y [...]; m [..., K];
    nP_static [...]: bound on ||P D|| parts not involving attention (query leak + sum a ||P(V - V')||, already maximised);
    nVdiff [..., T]: ||P V_j - z|| bounds. Returns (E, parts)."""
    lo, hi = att_box(sm, dlo, dhi, mask)
    base = (am[..., None] * vhat).sum(-2)
    up = lp_max(vhat + eta, lo, hi) - base + (am[..., None] * eta_mech).sum(-2)
    dn = -lp_max(-(vhat - eta), lo, hi) - base - (am[..., None] * eta_mech).sum(-2)
    if shared_values:      # mechanism uses the network's own values: sum (a - a')(vhat + e), |e| <= eta
        dev_ = np.where(mask, np.maximum(hi - am, am - lo), 0)[..., None]
        up = lp_max(vhat, lo, hi) - base + (dev_ * eta).sum(-2); dn = -lp_max(-vhat, lo, hi) - base - (dev_ * eta).sum(-2)
    rD = np.maximum(np.maximum(up, -dn), 0) + qleak          # r_t.D in [dn - qleak, up + qleak]
    # ||sum_j (a_j - a'_j)(P V_j - z)|| <= sum (a-a')^+ n_j + sum (a'-a)^+ n_j, each part <= min(sum (hi-a')^+ n, TV * max n), TV <= 1
    pu = np.where(mask, np.maximum(hi - am, 0), 0); pd = np.where(mask, np.maximum(am - lo, 0), 0)
    tv = np.minimum(1.0, np.minimum(pu.sum(-1), pd.sum(-1))); nmax = np.where(mask, nVdiff, 0).max(-1)
    nPD = nP_static + np.minimum((pu * nVdiff).sum(-1), tv * nmax) + np.minimum((pd * nVdiff).sum(-1), tv * nmax)
    ds = nPD / np.sqrt(d); sx_lo = sig_y - ds
    ok = sx_lo > 0
    G = rD / np.where(ok, sx_lo, 1)[..., None] + np.abs(m) * (ds / np.where(ok, sx_lo, 1))[..., None]
    E = np.where(ok & np.isfinite(G.max(-1)), G.max(-1), np.inf)
    return E, dict(attn=(np.maximum(up, -dn)).max(-1), qleak=qleak.max(-1), sigma=(np.abs(m).max(-1) * ds), tv_box=tv, sx_lo=sx_lo)


def vertex_max(s: Any, rho: Any, w: Any, mask: Any) -> Any:
    """exact max over delta in prod [-rho_j, rho_j] of sum_j softmax(s + delta)_j w_j  (s, rho, mask [..., T]; w [..., T, K]).
    Stationarity: d/d delta_j = a_j (w_j - f), so the optimum puts +rho on keys with w_j above the optimum value and -rho below: a
    threshold vertex in descending-w order. All T+1 thresholds are evaluated with prefix sums (FC_PLAN §3.3c)."""
    mx = np.where(mask, s + rho, -np.inf).max(-1, keepdims=True)
    ep = np.where(mask, np.exp(s + rho - mx), 0.0)[..., None]; em = np.where(mask, np.exp(s - rho - mx), 0.0)[..., None]
    o = np.argsort(-np.where(mask[..., None], w, -np.inf), axis=-2)
    ws = np.take_along_axis(w, o, -2); eps_ = np.take_along_axis(np.broadcast_to(ep, w.shape), o, -2); ems = np.take_along_axis(np.broadcast_to(em, w.shape), o, -2)
    ws = np.where(np.isfinite(ws), ws, 0.0)
    cpn = np.cumsum(eps_ * ws, -2); cpd = np.cumsum(eps_, -2); cmn = np.cumsum(ems * ws, -2); cmd = np.cumsum(ems, -2)
    totn, totd = cmn[..., -1:, :], cmd[..., -1:, :]
    z = np.zeros_like(cpn[..., :1, :])
    num = np.concatenate([z, cpn], -2) + totn - np.concatenate([z, cmn], -2)
    den = np.concatenate([z, cpd], -2) + totd - np.concatenate([z, cmd], -2)
    return (num / den).max(-2)
