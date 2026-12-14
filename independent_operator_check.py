#!/usr/bin/env python3
"""Independent distinct-discretisation operator check for Erdos #142 (v5).

Directly iterates the continuum integral operator recursion from the mathematical definitions
using midpoint / 2-point Gauss quadrature on uniform cells (completely distinct from the
exact integer DP1 Lipschitz-secant verifier verify_dp1.py) and reproduces:
  1. Elsholtz-Roth (2026) slope-1 no-notch baseline        (~0.5549931)
  2. LaVerdi (2026) K=2 apex-notch cut family              (~0.56030244 -> C ~ 2.5856873)
  3. Present work K=4 depth-4 apex-notch cut family        (~0.56030296 -> C ~ 2.5856852)
  4. Present work K=4 with notch disabled (ablation)       (~0.5592693)

Standard library + math only (zero third-party dependencies).
"""
import math
import sys
import time
from fractions import Fraction as Fr


def step_gauss(b, F, cut, Q):
    """Apply B^+(b, F; c, s) on Q uniform cells over [0, 3/4) via exact piecewise-constant integration
    evaluated at 2-point Gauss-Legendre nodes per cell. Completely distinct from DP1 secant."""
    c, s = cut
    h = 0.75 / Q
    q = Q // 3
    pref = [0.0] * (Q + 1)
    for i in range(Q):
        pref[i + 1] = pref[i] + b[i] * h
    tot = pref[Q]
    pq = pref[q]

    def I(x):
        if x <= 0.0:
            return 0.0
        if x >= 0.75:
            return tot
        k = int(x / h)
        if k >= Q:
            return tot
        return pref[k] + (x - k * h) * b[k]

    def R(x):
        if x <= 0.25:
            return I(x)
        return pq + F * (x - 0.25)

    g1 = 0.5 - 0.5 / math.sqrt(3.0)
    g2 = 0.5 + 0.5 / math.sqrt(3.0)
    out = [0.0] * Q
    for j in range(q):
        acc = 0.0
        for g in (g1, g2):
            w = (j + g) * h
            U = c + s * (w + 0.25)
            ph = max(0.0, U - 0.25)
            acc += 2.0 * (R(U) - R(ph))
        out[j] = 0.5 * acc
    for j in range(q, Q):
        acc = 0.0
        for g in (g1, g2):
            w = (j + g) * h
            C = max(0.0, c + s * (w - 0.25))
            acc += tot - I(C)
        out[j] = 0.5 * acc
    return out


def notch_gauss(b, cut, Q):
    """Direct 2D Gauss-Legendre integration of the apex-shifted notch int_0^{1/8} int_{phi}^{min(ga,1/4)} b(t) dt d(om)."""
    c, kap = cut
    b0 = c + kap * 0.25
    ta = max(0.0, b0 + kap * 0.125 - 0.25)
    h = 0.75 / Q
    q = Q // 3
    pref = [0.0] * (q + 1)
    for i in range(q):
        pref[i + 1] = pref[i] + b[i] * h

    def I_low(x):
        if x <= 0.0:
            return 0.0
        if x >= 0.25:
            return pref[q]
        k = int(x / h)
        if k >= q:
            return pref[q]
        return pref[k] + (x - k * h) * b[k]

    # Integrate over omega in [0, 1/8) using M_om = Q // 2 cells with 2-point Gauss quadrature
    M = max(200, Q // 2)
    dom = 0.125 / M
    g1 = 0.5 - 0.5 / math.sqrt(3.0)
    g2 = 0.5 + 0.5 / math.sqrt(3.0)
    vol = 0.0
    for j in range(M):
        acc = 0.0
        for g in (g1, g2):
            om = (j + g) * dom
            ph = max(0.0, b0 + kap * om - 0.25)
            ga = ((1.0 - 8.0 * om) * (b0 - kap * om) + 16.0 * om * ta) / (1.0 + 8.0 * om)
            hi = min(ga, 0.25)
            if hi > ph:
                acc += I_low(hi) - I_low(ph)
        vol += 0.5 * acc * dom
    return vol


def iterate_tower(cuts, notch_on=True, Q=1200, iters=65):
    """Direct dimension iteration:
      beta_{d+1} = B_0(beta_d, f_{d-1})
      S_0 = beta_{d-K}, S_k = B_k(S_{k-1}, f_{d-K-2+k}) for k=1..K
      f_d = int S_K + [V_N(S_{K-1}; cut_K) if notch_on]
    Returns stabilized ratio f_d / f_{d-1} and corresponding C(lambda)."""
    K = len(cuts) - 1
    h = 0.75 / Q
    hist_b = [[1.0] * Q for _ in range(K + 3)]
    hist_f = [0.75 for _ in range(K + 3)]
    lam = 0.5
    for _ in range(iters):
        # Next beta_{d+1} = B_0(beta_d, f_{d-1})
        b_next = step_gauss(hist_b[-1], hist_f[-2], cuts[0], Q)
        # Side tower for f_{d+1}: starts from beta_{d+1-K} = hist_b[-K]
        S_prev = hist_b[-K]
        S_cur = S_prev
        for k in range(1, K + 1):
            S_prev = S_cur
            f_in = hist_f[-K - 2 + k]
            S_cur = step_gauss(S_prev, f_in, cuts[k], Q)
        f_next = sum(S_cur) * h + (notch_gauss(S_prev, cuts[K], Q) if notch_on else 0.0)
        lam = f_next / hist_f[-1]
        # Normalize history by lam to prevent underflow
        hist_b = [[v / lam for v in row] for row in hist_b[1:]] + [[v / lam for v in b_next]]
        hist_f = [v / lam for v in hist_f[1:]] + [f_next / lam]
    C = 2.0 * math.sqrt(2.0 * math.log(1.0 / lam) / math.log(2.0))
    return lam, C


def main():
    t0 = time.time()
    Q = int(sys.argv[1]) if len(sys.argv) > 1 else 2400
    assert Q % 3 == 0, "Q must be divisible by 3 so w=1/4 aligns with cell boundary"
    cases = [
        ("ER 2026 slope-1 (no notch)", [(-1 / 12, 1.0), (-1 / 12, 1.0)], False, 0.5549931),
        ("LaVerdi 2026 K=2 cuts (apex)", [
            (-2383 / 10000, 181 / 125),
            (-413 / 2000, 343 / 250),
            (-1249 / 10000, 5827 / 5000),
        ], True, 0.56030244),
        ("Kawane v4/v5 K=4 cuts (apex)", [
            (-2383 / 10000, 579 / 400),
            (-1199 / 5000, 14513 / 10000),
            (-2371 / 10000, 2903 / 2000),
            (-259 / 1250, 3427 / 2500),
            (-1249 / 10000, 11647 / 10000),
        ], True, 0.56030296),
        ("Kawane v4/v5 K=4 (no notch ablation)", [
            (-2383 / 10000, 579 / 400),
            (-1199 / 5000, 14513 / 10000),
            (-2371 / 10000, 2903 / 2000),
            (-259 / 1250, 3427 / 2500),
            (-1249 / 10000, 11647 / 10000),
        ], False, 0.5592693),
    ]
    print(f"=== INDEPENDENT GAUSS-QUADRATURE OPERATOR CROSS-CHECK (Q={Q}) ===")
    for name, cuts, notch_on, ref in cases:
        lam, C = iterate_tower(cuts, notch_on=notch_on, Q=Q)
        diff = abs(lam - ref)
        print(f"  {name:38s}: lambda={lam:.10f} (ref={ref:.8f}, |diff|={diff:.2e}) -> C={C:.10f}")
        assert diff < 5e-6, f"Unexpected discrepancy on {name}: {lam} vs {ref}"
    print(f"ALL 4 INDEPENDENT OPERATOR CROSS-CHECKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
