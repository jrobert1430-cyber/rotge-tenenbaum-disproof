# Disproof of Rotgé & Tenenbaum's Integral Box Uniqueness Conjecture (arXiv:2602.02349)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25026283.svg)](https://doi.org/10.5281/zenodo.25026283)

A standalone, zero-dependency **Lean 4.36.0 kernel-verified disproof** of the open uniqueness conjecture of J. Rotgé and G. Tenenbaum (*On integral boxes of minimal surface*, [arXiv:2602.02349](https://arxiv.org/abs/2602.02349), 2026), formalized as `Arxiv.«2602.02349».minimum_surface_box_unique` in `google-deepmind/formal-conjectures`.

- **Zenodo Concept DOI:** [`10.5281/zenodo.25026283`](https://doi.org/10.5281/zenodo.25026283) (Public v2: [`10.5281/zenodo.25026287`](https://zenodo.org/records/25026287))

## Plain-English Summary (Register A)

Given a positive integer volume $n$, imagine building a rectangular box with positive integer edge lengths $(a, b, c)$ whose product is $n$ ($a b c = n$) so that its surface area $2(ab + bc + ca)$ is as small as possible. For example, for volume $n = 4$, the box $(1, 2, 2)$ has half-surface area $2 + 4 + 2 = 8$, which uniquely beats $(1, 1, 4)$ ($1 + 4 + 4 = 9$).

Rotgé and Tenenbaum proved that the optimal box is always unique in dimension $k = 2$, verified uniqueness numerically for $k \in \{3, 4, 5\}$ and $n \le 10^8$, and left uniqueness for general $(n, k)$ open.

**Result:** Uniqueness is **false** already in dimension $k = 3$. At volume
$$n = 218{,}877{,}193{,}308{,}559{,}788{,}381 = 3 \cdot 19 \cdot 71 \cdot 109 \cdot 131 \cdot 457 \cdot 661 \cdot 3541^2,$$
two **distinct** sorted integer boxes achieve the exact same global minimum half-surface area $110{,}533{,}689{,}768{,}463$:
- **Box 1:** $(4{,}776{,}809,\; 6{,}525{,}503,\; 7{,}021{,}803)$
- **Box 2:** $(4{,}854{,}711,\; 6{,}147{,}961,\; 7{,}333{,}411)$

## Impact ("So What?")
- **Sharp smaller counterexample to an open 2026 conjecture:** Rules out any universal uniqueness theorem for minimum-surface integral boxes $(P_{n,k})$ for $k \ge 3$ and explains why Rotgé & Tenenbaum's numerical check up to $10^8$ missed the first failure (the refinement-matrix geometry requires enough prime separation to avoid recombination divisors).
- **Relation to prior `formal-conjectures` PR `#8687`:** An independent 9-prime squarefree Lean 4 counterexample of volume $n \approx 3.52 \times 10^{29}$ (30 digits, $3^9 = 19{,}683$ ordered splits) was previously submitted in [`google-deepmind/formal-conjectures#8687`](https://github.com/google-deepmind/formal-conjectures/pull/8687) (`2026-11-29`). The counterexample archived here ($n \approx 2.19 \times 10^{20}$, 21 digits, only 384 divisors) is **$1.607 \times 10^9$ times smaller** (9 orders of magnitude tighter) and verified in a single standalone, zero-Mathlib Lean 4.36.0 file.
- **Constructive method:** The $3 \times 3$ refinement-matrix + hyperbola $X \cdot Y = A_c B_c$ + divisibility-cancellation method generalizes directly to produce further counterexamples and test higher dimensions $k \ge 4$.
- **Boundary:** Does not determine the *smallest* counterexample volume $n_{\min}$ (certifies $10^8 < n_{\min}(3) \le 2.19 \times 10^{20}$).

## Exact Specification & Verification (Register B)

- **Lean 4.36.0 proof:** [`RotgeTenenbaumDisproof.lean`](RotgeTenenbaumDisproof.lean) (standalone `Init`/`Std`, zero Mathlib required, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
- **Independent Python verifier:** [`verify.py`](verify.py) (zero-dependency stdlib Python arbitrary-precision check over all 384 divisors of $n$).

### Reproduce Verification
```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean RotgeTenenbaumDisproof.lean
python3 verify.py
```
