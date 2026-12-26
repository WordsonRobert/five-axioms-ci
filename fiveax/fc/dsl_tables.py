"""FC3: evaluation tables of FC-DEF-E (fiveax/fc/dsl.py) and M''s own intermediates, both enclosed in outward-rounded intervals.
Tables are stored as point values (dyadic rationals) with one certified radius per table, so each table entry is one rational."""
from __future__ import annotations
from typing import Any
import numpy as np
from fiveax.fc import iv
from fiveax.fc.iv import I
from fiveax.fc.twin_iv import ln_iv, softmax_iv, Tables

D = 64


def centre(x: I) -> I:
    mu = x.sum(-1) * (1.0 / D); return x - I(mu.lo[..., None], mu.hi[..., None])


def to_tab(x: I) -> dict[str, Any]:
    p = x.mid(); r = float(iv.up(np.maximum(p - x.lo, x.hi - p)).max()); return dict(p=p, r=r)


def frames(tbv: Tables) -> dict[str, I]:
    """frame vectors (columns) for the projections, as interval matrices [64, r]."""
    w = tbv.w; g2, b2 = w.ln[1]; gf = w.ln[2][0]
    pq = centre(iv.pt(tbv.qV.T)); pq = I(pq.lo.T.copy(), pq.hi.T.copy())                    # P q_r
    Wo_pq = iv.bmm(iv.pt(w.Wo[1]), pq, "ab,bc->ac"); WvWo_pq = iv.bmm(iv.pt(w.Wv[1]), Wo_pq, "ab,bc->ac")
    Ui = iv.pt(w.U); mu = Ui.sum(-1) * (1.0 / Ui.lo.shape[-1]); gU = iv.pt(gf[:, None]) * (Ui - I(mu.lo[:, None], mu.hi[:, None]))
    rr = centre(I(gU.lo.T.copy(), gU.hi.T.copy())); rr = I(rr.lo.T.copy(), rr.hi.T.copy())   # r = P(gf * Uc) enclosed (FC-AMEND-FR)
    Wo_r = iv.bmm(iv.pt(w.Wo[1]), rr, "ab,bc->ac"); WvWo_r = iv.bmm(iv.pt(w.Wv[1]), Wo_r, "ab,bc->ac")
    g = iv.pt(g2[:, None])
    return dict(al=iv.pt(tbv.al), be=iv.pt(tbv.be), pV=iv.pt(tbv.pV), Fq=g * WvWo_pq, Fr=g * WvWo_r, qy=pq,
                _cq=iv.bmm(iv.pt(b2[None]), WvWo_pq, "ab,bc->ac")[0], _cr=iv.bmm(iv.pt(b2[None]), WvWo_r, "ab,bc->ac")[0])


def build(tbv: Tables, sV: Any, sA: Any) -> dict[str, Any]:
    F = frames(tbv); h0c, v1c = centre(tbv.h0), centre(tbv.v1); tb: dict[str, Any] = {}
    for f in ("al", "be", "pV", "Fq", "Fr", "qy"):
        tb["H_" + f] = to_tab(iv.bmm(h0c, F[f], "ktd,dr->ktr")); tb["V_" + f] = to_tab(iv.bmm(v1c, F[f], "ktd,dr->ktr"))
    for k in ("nRa", "sR", "nPR", "nEt2", "psi1", "nv1"):
        tb[k] = to_tab(getattr(tbv, k))
    tb["s"] = dict(sA=np.asarray(sA, iv.DT), sV=np.asarray(sV, iv.DT), cq=F["_cq"], cr=F["_cr"], s17c=tbv.s17c, sV17c=tbv.sV17c,
                   s117c=tbv.s117c, orth1=tbv.orth1, orthV=tbv.orthV)
    return tb


def mech_iv(x: Any, tbv: Tables, C: Any, rung: str) -> tuple[dict[str, I], I]:
    """M''s own intermediates (counted in DL(M')) and an interval for the true error ||cgap(net, M')||_inf."""
    w, T = C.w, C.T; n = len(x); g2, b2 = w.ln[1]; gf, bf = w.ln[2]
    pv = np.concatenate([x[:, :1], x[:, :-1]], 1); jj = np.broadcast_to(np.arange(T), x.shape); At = (pv, x, jj)
    mask = np.broadcast_to(np.tril(np.ones((T, T), bool)), (n, T, T))
    h0 = tbv.h0[x, jj]; u1, _, _ = ln_iv(h0, *w.ln[0])
    q1 = iv.matmul(u1, w.Wq[0]); k1 = iv.matmul(u1, w.Wk[0]); v1 = iv.matmul(iv.matmul(u1, w.Wv[0]), w.Wo[0])
    a1 = softmax_iv(iv.bmm(q1, k1, "nid,njd->nij") * (1 / 8), mask)
    def tr(z: I) -> I:
        return I(z.lo.transpose(0, 2, 1), z.hi.transpose(0, 2, 1))
    h1 = h0 + iv.bmm(a1, tr(v1), "nij,ndj->nid")
    u2, s2, _ = ln_iv(h1, g2, b2); kx = iv.matmul(u2, w.Wk[1]); V2 = iv.matmul(iv.matmul(u2, w.Wv[1]), w.Wo[1])
    q = tbv.qiv[At] + tbv.Eriv[At] if rung == "M2" else tbv.qiv[At]
    sm = iv.bmm(q, kx, "nid,njd->nij"); am = softmax_iv(sm, mask)
    y = h1 + iv.bmm(am, tr(V2), "nij,ndj->nid")
    yc = centre(y); sy = iv.sqrt(iv.sq(yc).sum(-1) * (1.0 / D) + 1e-5)
    Uc = w.U - w.U.mean(1, keepdims=True)
    m = iv.matmul(yc / I(sy.lo[..., None], sy.hi[..., None]) * iv.pt(gf), Uc)
    qn = iv.matmul(u2, w.Wq[1]) * (1 / 8); an = softmax_iv(iv.bmm(qn, kx, "nid,njd->nij"), mask)
    x2 = h1 + iv.bmm(an, tr(V2), "nij,ndj->nid")
    lnx, _, _ = ln_iv(x2, gf, bf); lny, _, _ = ln_iv(y, gf, bf)
    err = iv.imax(iv.absv(iv.matmul(lnx - lny, Uc)), -1)
    return dict(a1=a1, s2=s2, sm=sm, am=am, sy=sy, m=m), err
