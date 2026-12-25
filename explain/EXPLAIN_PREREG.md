# EXPLAIN_PREREG — pre-registration for the Locking-In plan (written 2026-12-23, before any new training)

Plan: explain/PLAN_LOCKING_IN.md. This file is hashed in explain/HASHES. Changes go to explain/AMENDMENTS.md, each with its reason and diff.
Choices the plan leaves open are marked AGENT-DECIDED (round-4 rule: the weakest reading that supports the paper; between two options, the more conservative).

## 1. Target models
Data: A0 generator. P_d(s,·) ~ Dir(α Q[s]), Q = 0.9·Dir(1) + 0.1/K, universe seed 0, α = 4, 16 384 training documents per seed
(independent data: stream 100+seed). Evaluation: 1 024 stream-5 documents. Monitoring: 256 stream-4 documents.

Architecture `ExplainNet` (fiveax/models/explain_net.py), row-vector convention:
- h⁰_j = E[x_j] + P[j]. E is K×d, P is T×d (learned).
- For layers ℓ = 1, 2, single head: score s^ℓ_{ij} = h^{ℓ-1}_i Wq_ℓ Wk_ℓᵀ h^{ℓ-1}_jᵀ / √d, causal softmax over j ≤ i, and
  h^ℓ_i = h^{ℓ-1}_i + Σ_j a^ℓ_{ij} h^{ℓ-1}_j Wv_ℓ Wo_ℓ.
- logits_i = h²_i U, with U (d×K) untied. No LayerNorm, no biases, no MLP.
- Init N(0, 0.02²) for every matrix.

| ID | K | T | d | layers | MLP | Role |
|---|---|---|---|---|---|---|
| M-S | 4 | 32 | 16 | 2 | no | Tier 1 target |
| M-A0 | 8 | 64 | 32 | 2 | no | Tier 2 target |
| M-1L | 4 | 32 | 16 | 1 | no | ablation |
| M-MLP | 4 | 32 | 16 | 2 | yes (pre-act ReLU MLP 4d, no LN) | ablation |
| M-S-d8, M-S-d32 | 4 | 32 | 8 / 32 | 2 | no | width sweep |

Training recipe (all models): AdamW, lr 3e-3, weight decay 0, batch 64, seeds 0–4, `FIVEAX_THREADS=1`.
Convergence rule final20: every 500 steps from 5 000, stop at the first check s with |NLL(s) − NLL(s′)| < 0.001, where s′ is the last check ≤ 0.8 s.
Cap 30 000 steps; a run stopped by the cap is reported as not converged.

## 2. Checkpoint selection
The final checkpoint of each run, under the convergence rule. Never chosen for explainability.
**The Tier-1 target is seed 0 of M-S** (AGENT-DECIDED: fixed in advance, so that no seed is picked for being easy). Seeds 1–4 are reported empirically.

## 3. M-S gate (before any Lean work)
w(N) = Σ(p − Q[s])·(ĥ − Q[s]) / Σ‖ĥ − Q[s]‖² over evaluation positions in the bin (analysis/d0ab.py `w_hat`; ĥ = in-context successor
frequencies of the current state s, N = its in-context count). Bins: N ∈ {5–7, ≥ 8}.
**Pass:** w(N) < N̄/(N̄+α) in both bins for all 5 seeds, where N̄ is the bin's mean N (the bin-averaged Bayes weight Σ N/(N+α)·‖ĥ−Q‖² / Σ‖ĥ−Q‖²).
**If it fails,** move through this grid in order, re-training each time, and log each move: (K,T,d) = (4,48,16), (4,32,24), (4,48,24), (6,32,16),
(6,48,16), (6,32,24), (6,48,24). The plan's set {K∈{4,6}, T∈{24,32,48}, d∈{16,24}} minus T = 24 (AGENT-DECIDED: shorter contexts give fewer N ≥ 5 positions).

## 4. Read-off formulas (exact functions of θ; nothing is fitted to outputs)
Notation: OV_ℓ = Wv_ℓ Wo_ℓ, G = Wq₂ Wk₂ᵀ/√d. "Previous" at position 0 means position 0 itself (layer 1 at i = 0 can only attend to 0).

Mechanistic layer 1: position j attends exactly to j−1 (j ≥ 1); position 0 attends to 0. So h¹_j(mech) = E[x_j] + P[j] + (E[x_{j−1}] + P[j−1]) OV₁.

Layer-2 score of the mechanistic residual, split:
- query q_i = E[x_i] + R_i, with R_i = P[i] + (E[x_{i−1}] + P[i−1]) OV₁;
- key k_j = F[x_{j−1}] + S_j, with F[b] = E[b] OV₁ and S_j = E[x_j] + P[j] + P[j−1] OV₁.
- B[a,b] = E[a] G F[b]ᵀ (K×K).
- **β** = mean of diag B − mean of off-diagonal B.
- **p(i,j)** = the expectation of q_i G k_jᵀ − β·[x_{j−1} = x_i] when every token is independent and uniform on {0..K−1} (a mean-field over tokens;
  this includes the off-diagonal mean of B). For j = 0 there is no match term; p(i,0) is the uniform-token expectation of q_i G k_0ᵀ.
- **σ** (sink, reported) = mean over i ≥ 1 of [p(i,0) − mean_{1≤j≤i} p(i,j)].
- Mechanistic scores: s_M(i,j) = β·[j ≥ 1 ∧ x_{j−1} = x_i] + p(i,j); a_M = causal softmax of s_M.

Readout tables (from h²_i U with the mechanistic h¹):
- D[a,y] = E[a]U, D₁[a,y] = E[a] OV₁ U, b[i,y] = (P[i] + P[i−1] OV₁) U;
- V[a,y] = E[a] OV₂ U, V₁[a,y] = E[a] OV₁ OV₂ U, v[j,y] = (P[j] + P[j−1] OV₁) OV₂ U.

**Mechanistic logits:** M(c,i)_y = D[x_i,y] + D₁[x_{i−1},y] + b[i,y] + Σ_{j≤i} a_M(i,j)·(V[x_j,y] + V₁[x_{j−1},y] + v[j,y]).

AGENT-DECIDED (amendment of the plan's formula, declared before training): the plan's M has D and V only. Here the previous-token and positional
readout tables (D₁, b, V₁, v) are added. They are read off exactly and needed for a non-vacuous ε. The plan's minimal M is also reported as M_min.

**Error norm.** ε(c,i) = max_y |(net − M)(c,i)_y − mean_y (net − M)(c,i)|. That is the ℓ∞ norm of the centred logit difference; softmax is invariant to
additive constants. Then max-log-ratio ≤ 2ε, KL ≤ 2ε, and TV ≤ e^{2ε} − 1.

## 5. Empirical ε (E5) and the target
Measured on M-S seed 0 (and reported for all seeds and models):
- (i) 10⁶ random A0 contexts (stream 6);
- (ii) adversarial search: 200 hill-climbing restarts × 2 000 single-token mutations, plus a beam search of width 64 over token sequences,
  maximising max_i ε(c,i);
- (iii) structured: constant sequences, period-2 and period-3 alternations, all contexts where x_T appears nowhere earlier (N = 0), and a sequence
  with all K² transitions.
Every value is reported per regime N_c(x_i) ∈ {0, 1, ≥2}. **ε_target(regime) = 2 × the adversarial maximum in that regime.** The Lean target is ε ≤ ε_target.

## 6. Departure (E6) and the success criterion
- From M-S (seed 0, then all seeds): w_net(N), w_M(N), w_Bayes(N); S(net vs Bayes) and S(M vs Bayes). Our metric throughout: H², S, and E with
  document-bootstrap + seed-jackknife CIs.
- **E_M = 1 − S(M)/S(Bayes),** where S is measured against the network. **Success: E_M ≥ 0.80** (lower 95% bound reported; the point estimate decides,
  as in the plan's "≥ 80%"). If E_M < 0.80: the pre-registered negative outcome, "the network is explained to ε but the departure lives in the residual". Tier-1 Lean continues.
- **H1/H2/H3 decomposition of w_net − w_Bayes,** by sequential ablation of M, in this order:
  - H1 (finite-β leakage): w(M) − w(M with β → ∞). With β → ∞, attention is restricted to matching positions, with p kept among them.
  - H3 (recency): w(M_{β→∞}) − w(M_{β→∞, flat p}), where flat p(i,j) := mean_{j′≤i} p(i,j′).
  - H2 (logit-linear readout): the rest, w(M_{β→∞, flat p}) − w_Bayes.
  - The reverse order (H3 first) is also reported. The closed form (L7) is derived for the same ablations.

## 7. Lean targets
- As in the plan, L1–L16.
- Weights are exported as exact dyadics (float32 → (Int mantissa, Nat exponent)) with SHA-256 in explain/weights/*.sha256.
  Every frozen-for-us statement names the weights file by hash.
- Statements live in lean/WIP/Explain*.lean (see DECISIONS: Comparator registration needs a protected-file amendment). Each is committed before its proof.
- Forbidden: as CLAUDE.md, plus ofReduceNat and trustCompiler. `decide +kernel` is allowed.

## 8. What is never done
No mechanism parameter is fitted to network outputs. No seed or checkpoint is chosen for explainability. No held-out condition of the old plan is touched. No tag is created.
