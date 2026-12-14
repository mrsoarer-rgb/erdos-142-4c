# Erdős Problem #142 / Constant 4c — Depth-4 DP1 Notched Tower & Lean 4.35.0 Formalization (v5.0)

**Author:** Reid Ryo Kawane ([ORCID: 0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))  
**Preprint (Zenodo v5.0):** [https://doi.org/10.5281/zenodo.25133048](https://doi.org/10.5281/zenodo.25133048)  
**Optimization Problems PR:** [teorth/optimizationproblems#742](https://github.com/teorth/optimizationproblems/pull/742)

Erdos Problem #142 (Constant 4c) - Depth-4 Variable-Slope DP1 Notched Tower (Version 5.0)
Certified Upper Bound: C_4c <= 2.5856858564 (c <= 2.1527246828) at lambda = 56030279/100000000
Author: Reid Ryo Kawane (R4 Industries Kauai LLC; ORCID: 0009-0001-5616-7112)
Date: December 12, 2026

WHAT IS NEW IN VERSION 5.0 (DIRECT RESPONSE TO REFEREE SEAT K142 REVIEW)
------------------------------------------------------------------------
The certified witness cert_dp1_k4_n24000.json (SHA-256 392ba751...) and exact verifier
verify_dp1.py (SHA-256 8e839a28...) are preserved byte-for-byte unchanged from Version 4.0.
Version 5.0 closes all textual, proof-completeness, attribution, and Lean build gaps:
  1. Complete self-contained proofs of Lemma 2, Theorem N2 (all Cases 1, 2, 3(L), 3(Na)),
     and Theorem NP2 (boundedness, midpoint convexity of Psi across all 3 zone pairs and
     tau_a = 0 / > 0, all Cases 1-6 including x=z and all 3 Case 4 height regimes, plus an
     explicit quantitative linear volume-loss bound vol(N_a \ N') <= eps_0/4 + eta/8 + rho/4).
  2. Expanded standalone ZERO-MATHLIB Lean 4.35.0 suite (R4BehrendCore.lean: 37 theorems,
     0 sorry, 0 warnings, 0 custom axioms; ships with lean-toolchain + lakefile.toml so
     `lake build` compiles out-of-the-box in < 20 seconds without downloading Mathlib).
  3. Explicit attribution to Alexander LaVerdi [LaV2026] (Theorems B, P, N2, NP2, apex notch,
     and verify.py fixed-point / notch / c_bounds helper lineage).
  4. Explicit finite-dimensional base seeds up to d_0 = 7 (covering F_{d-5} for K = 4).
  5. Independent distinct-discretisation Gauss-quadrature operator cross-check
     (independent_operator_check.py) reproducing ER 2026, LaVerdi K=2, Kawane K=4, and ablation.

QUICK VERIFICATION COMMANDS (PURE PYTHON 3 STDLIB + ZERO-MATHLIB LEAN 4.35.0)
-----------------------------------------------------------------------------
1. Exact DP1 certificate replay (~1.3 s, zero third-party packages):
     python verify_dp1.py cert_dp1_k4_n24000.json 2.5856859

2. Positive/negative tamper suite + 48,000-endpoint pure-Fraction blind replay:
     python run_controls_dp1.py cert_dp1_k4_n24000.json verify_dp1.py

3. Distinct-discretisation Gauss-quadrature continuum operator check (~2.6 s):
     python independent_operator_check.py 2400

4. Zero-Mathlib Lean 4.35.0 build (37 theorems, 0 sorry, 0 warnings, < 20 s):
     lake build
     lean R4BehrendCore.lean

Optional Mathlib companion (Real.log / Real.exp instantiation):
     optional_mathlib/R4BehrendPotential.lean (tested against Mathlib v4.33.1).
