#!/usr/bin/env python3
"""verify_dp1.py — Standalone pure-stdlib EXACT INTEGER / FRACTION verifier for
Depth-K Discontinuous Piecewise-Linear (DP1) Affine-Cut + Apex-Shifted Notch Behrend Towers.

Zero floats on the certified decision path. Pure Python 3.8+ standard library only.
Checks:
  1. Strict schema, positivity, and affine-cut admissibility side conditions:
     - n positive multiple of 3; K >= 1; A, D length-n lists of positive ints; F1 positive int;
     - lambda rational in (0, 1); K+1 affine cuts (c, s) with s > 0, U(0) >= 0, U(1/4) <= 1/2;
     - if notch == "apex", cut_K satisfies (N0): 0 <= beta' <= 1/4, kappa > 0, U(1/4) <= 1/2.
  2. (M) Main-tower pointwise DP1 inequality on every real w in [0, 3/4):
     Using the exact Lipschitz secant lower-bound theorem:
       m*(y-x) <= f(y)-f(x) <= M*(y-x) on [a,b] ==> f((1-u)a+u*b) >= (1-u)f(a) + u*f(b) - (M-m)(b-a)/4,
     verifies out_A[j] >= lambda * A[j] and out_D[j] >= lambda * D[j] on EVERY cell j = 0..n-1
     (with out_A[j] >= 0 and out_D[j] >= 0 asserted without upward clamping).
  3. (S_K) Depth-K side-tower free-set inequality:
       int_0^{3/4} S_K(w) dw + V_N(S_{K-1}; cut_K) >= lambda^{K+1} * F1
     in 100% exact integer / Fraction arithmetic, with exact sub-cell quadratic notch lower bound V_N.
  4. (C) Rigorous upper bound C(lambda) = 2 * sqrt(2 * log2(1 / lambda)) < target
     via exact rational atanh series with geometric remainder bound.
"""

from fractions import Fraction as Fr
import json
from math import isqrt, lcm
import sys
import time

sys.dont_write_bytecode = True


def step_dp1_exact(A, D, F, cut, n):
    """Exact integer DP1 lower bound for B^+(F; cut).
    Input: A[0..n-1], D[0..n-1] non-negative ints, F non-negative int, cut=(c, s) Fractions.
    Returns (out_A, out_D, K) where for EVERY cell j and EVERY u in [0, 1):
      exact_step(b, F)(j*h + u*h) >= ((1 - u) * out_A[j] + u * out_D[j]) / K.
    All endpoints are asserted >= 0 (zero upward clamping!).
    """
    c, s = cut
    G = lcm(c.denominator, s.denominator)
    q = n // 3
    # Coordinate scaling: x = X / Delta with Delta = 16 * n * G, H = 12 * G = h * Delta!
    H = 12 * G
    Delta = 16 * n * G
    assert H * n == 3 * (Delta // 4)
    D4 = Delta // 4          # = 4 * n * G = q * H
    assert D4 == q * H

    cD = int(c * Delta)
    assert c * Delta == cD
    sH = int(s * H)
    assert s * H == sH
    sD4 = int(s * D4)
    assert s * D4 == sD4

    # Prefix integer sums P2[k] = sum_{i<k} (A[i] + D[i])
    P2 = [0] * (n + 1)
    b_min = [0] * n
    b_max = [0] * n
    for i in range(n):
        ai = A[i]
        di = D[i]
        P2[i + 1] = P2[i] + ai + di
        if ai <= di:
            b_min[i] = ai
            b_max[i] = di
        else:
            b_min[i] = di
            b_max[i] = ai

    H2 = H * H
    tot_sc = H2 * P2[n]
    Iq_sc = H2 * P2[q]

    def I_sc(X):
        if X <= 0:
            return 0
        if X >= 3 * D4:
            return tot_sc
        k = X // H
        r = X - k * H
        return H2 * P2[k] + 2 * H * r * A[k] + r * r * (D[k] - A[k])

    def R_sc(X):
        if X <= D4:
            return I_sc(X)
        return Iq_sc + 2 * H * F * (X - D4)

    def rmm_b(X0, X1):
        """Exact min and max of b on [X0/Delta, X1/Delta] subset [0, 3/4] with X0 < X1."""
        assert 0 <= X0 < X1 <= 3 * D4
        k0 = X0 // H
        k1 = (X1 - 1) // H
        mn = b_min[k0]
        mx = b_max[k0]
        for k in range(k0 + 1, k1 + 1):
            if b_min[k] < mn:
                mn = b_min[k]
            if b_max[k] > mx:
                mx = b_max[k]
        return mn, mx

    def rmm_rho(X0, X1):
        """Exact min and max of rho(t) on [X0/Delta, X1/Delta] subset [0, 1/2] with X0 < X1."""
        assert 0 <= X0 < X1 <= 2 * D4
        if X1 <= D4:
            return rmm_b(X0, X1)
        if X0 >= D4:
            return F, F
        mn, mx = rmm_b(X0, D4)
        if F < mn:
            mn = F
        if F > mx:
            mx = F
        return mn, mx

    out_A = [0] * n
    out_D = [0] * n

    # Low zone j = 0..q-1: w in [j*h, (j+1)*h]
    # U(w) = c + s*(w + 1/4) -> in X-units: XU(j) = cD + sD4 + sH * j
    for j in range(q):
        XUl = cD + sD4 + sH * j
        XUr = XUl + sH
        assert 0 <= XUl < XUr <= 2 * D4
        Xpl = XUl - D4 if XUl > D4 else 0
        Xpr = XUr - D4 if XUr > D4 else 0
        fl = 2 * (R_sc(XUl) - R_sc(Xpl))
        fr = 2 * (R_sc(XUr) - R_sc(Xpr))

        mnU, mxU = rmm_rho(XUl, XUr)
        if Xpr == 0:
            mnP, mxP = 0, 0
        elif Xpl > 0:
            mnP, mxP = rmm_rho(Xpl, Xpr)
        else:
            # Kink cell: phi = 0 on [w_l, w*] and slope s on [w*, w_r]
            _, mxP = rmm_rho(0, Xpr)
            mnP = 0

        err = sH * H * ((mxU - mnU) + (mxP - mnP))
        va = fl - err
        vd = fr - err
        if va < 0 or vd < 0:
            raise ValueError(f"Negative DP1 low endpoint at j={j}: va={va}, vd={vd}")
        out_A[j] = va
        out_D[j] = vd

    # High zone j = q..n-1: w in [j*h, (j+1)*h]
    # C(w) = c + s*(w - 1/4) -> in X-units: XC(j) = cD - sD4 + sH * j
    half_sH_H = (sH * H) // 2
    assert half_sH_H * 2 == sH * H
    for j in range(q, n):
        XCl_raw = cD - sD4 + sH * j
        XCr_raw = XCl_raw + sH
        XCl = XCl_raw if XCl_raw > 0 else 0
        XCr = XCr_raw if XCr_raw > 0 else 0
        assert XCr <= 3 * D4
        fl = tot_sc - I_sc(XCl)
        fr = tot_sc - I_sc(XCr)

        if XCr == 0:
            mnC, mxC = 0, 0
        elif XCl > 0:
            mnC, mxC = rmm_b(XCl, XCr)
        else:
            # Kink cell: max(0, C(w)) = 0 then slope s
            _, mxC = rmm_b(0, XCr)
            mnC = 0

        err = half_sH_H * (mxC - mnC)
        va = fl - err
        vd = fr - err
        if va < 0 or vd < 0:
            raise ValueError(f"Negative DP1 high endpoint at j={j}: va={va}, vd={vd}")
        out_A[j] = va
        out_D[j] = vd

    K = 8 * n * H * (4 * G)
    assert K * 3 == 8 * n * H2
    return out_A, out_D, K


def sqrt_up(x, Z=1 << 48):
    assert x >= 0
    return Fr(isqrt(x.numerator * x.denominator * Z * Z) + 1, x.denominator * Z)


def notch_dp1_exact(A, D, K_prev, cut, n, M=4):
    """Exact rational lower bound V_N on notch integral int_0^{1/8} int_{phi}^{min(ga,1/4)} b(t) dt d(om).
    Splits each cell j in [0, q) into M exact equal sub-cells; on sub-cell [u0, u1],
    b(t) >= min((1-u0)*A[j] + u0*D[j], (1-u1)*A[j] + u1*D[j]) = min_sub / M (exact int / M!).
    """
    c, kap = cut
    b0 = c + kap / 4
    ta = max(Fr(0), b0 + kap / 8 - Fr(1, 4))
    q = n // 3
    hs = Fr(3, 4 * n * M)
    E = 1 << 80
    total_num = 0
    a2 = 8 * kap
    for j in range(q):
        aj = A[j]
        dj = D[j]
        for sub in range(M):
            v0 = (M - sub) * aj + sub * dj
            v1 = (M - sub - 1) * aj + (sub + 1) * dj
            b_sub_M = v0 if v0 <= v1 else v1  # exact M * min_b on sub-cell
            idx = j * M + sub
            t0 = idx * hs
            t1 = t0 + hs
            lim = min((t0 + Fr(1, 4) - b0) / kap, Fr(1, 8))
            if lim <= 0:
                continue
            a1 = 8 * b0 + kap - 16 * ta + 8 * t1
            a0 = b0 - t1
            disc = a1 * a1 - 4 * a2 * a0
            if disc <= 0:
                v = lim
            else:
                su = sqrt_up(disc)
                lo = (a1 - su) / (2 * a2)
                hi = (a1 + su) / (2 * a2)
                v = max(Fr(0), min(lo, lim)) + max(Fr(0), lim - max(hi, Fr(0)))
            m_int = (v.numerator * E) // v.denominator
            total_num += b_sub_M * m_int
    return hs * Fr(total_num, M * K_prev * E)


def _atanh_bounds(z, terms=45):
    z2 = z * z
    p = z
    lo = Fr(0)
    for k in range(terms):
        lo += p / (2 * k + 1)
        p *= z2
    rem = p / ((2 * terms + 1) * (1 - z2))
    return lo, lo + rem


def _ln_bounds(x):
    lo, hi = _atanh_bounds((x - 1) / (x + 1))
    return 2 * lo, 2 * hi


def c_bounds(lam, prec_exp=14):
    ln2_lo, ln2_hi = _ln_bounds(Fr(2, 1))
    l_lo, l_hi = _ln_bounds(1 / lam)
    c2_hi = 8 * l_hi / ln2_lo
    c2_lo = 8 * l_lo / ln2_hi
    S = 10 ** prec_exp
    c2_hi_S = c2_hi * S * S
    c2_lo_S = c2_lo * S * S
    c_up = Fr(isqrt(c2_hi_S.numerator // c2_hi_S.denominator) + 1, S)
    c_lo = Fr(isqrt(c2_lo_S.numerator // c2_lo_S.denominator), S)
    return c_lo, c_up, c2_hi


def parse_strict_rat(val):
    if not isinstance(val, str):
        raise ValueError(f"rational must be string, got {type(val).__name__}")
    return Fr(val)


def verify(J, target):
    try:
        assert J.get("format") == "r4-behrend-dp1-v1"
        n = J["n"]
        K_depth = J["K"]
        A = J["A"]
        D = J["D"]
        F1 = J["F1"]
        lam = parse_strict_rat(J["lambda"])
        cuts_raw = J["cuts"]
        kind = J["notch"]
        M_sub = J.get("notch_sub", 4)
        assert isinstance(n, int) and not isinstance(n, bool) and n > 0 and n % 3 == 0
        assert isinstance(K_depth, int) and not isinstance(K_depth, bool) and K_depth >= 1
        assert isinstance(M_sub, int) and not isinstance(M_sub, bool) and M_sub >= 1
        assert isinstance(A, list) and len(A) == n and isinstance(D, list) and len(D) == n
        assert all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in A)
        assert all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in D)
        assert isinstance(F1, int) and not isinstance(F1, bool) and F1 > 0
        assert kind in ("apex", "none") and len(cuts_raw) == K_depth + 1
        cuts = [(parse_strict_rat(a), parse_strict_rat(s)) for a, s in cuts_raw]
        tg = parse_strict_rat(str(target))
        assert 0 < lam < 1 and tg > 0
    except Exception as ex:
        return False, "FORMAT " + repr(ex)

    for i, (c, s) in enumerate(cuts):
        if not (s > 0 and c + s / 4 >= 0 and c + s / 2 <= Fr(1, 2)):
            return False, f"SIDE cut {i} violates s>0, U(0)>=0, U(1/4)<=1/2"
    cK, kK = cuts[-1]
    if kind == "apex" and not (0 <= cK + kK / 4 <= Fr(1, 4)):
        return False, "SIDE notch cut violates 0 <= beta' <= 1/4 (N0)"

    p, q_ = lam.numerator, lam.denominator

    # (M) Main-tower pointwise DP1 inequality: out_A[j]/K0 >= lam*A[j] and out_D[j]/K0 >= lam*D[j]
    mA, mD, K0 = step_dp1_exact(A, D, F1, cuts[0], n)
    worst = None
    for j in range(n):
        for side_lbl, lhs_v, rhs_v in (("L", mA[j], A[j]), ("R", mD[j], D[j])):
            l = lhs_v * q_
            r = p * rhs_v * K0
            if l < r:
                return False, f"(M) fails at cell {j}{side_lbl} ratio {l / r:.10f}"
            if worst is None or l * worst[1] < worst[0] * r:
                worst = (l, r, f"{j}{side_lbl}")

    # (S_K) Depth-K side chain:
    # s_0 = (A, D) with denom 1; at step k = 1..K_depth, F enters as lam^{k-1} * F1!
    # Keep curA, curD as integers with exact denominator curK (so profile is curA/curK, curD/curK).
    curA, curD, curK = A, D, 1
    prevA, prevD, prevK = A, D, 1
    p_pow = 1
    q_pow = 1
    for k in range(1, K_depth + 1):
        # We need step_dp1_exact on (curA/curK, curD/curK) with F = (p_pow / q_pow) * F1.
        # Scale both profile and F by (curK * q_pow):
        #   profile_int = cur * q_pow   (exact int!)
        #   F_int       = p_pow * F1 * curK  (exact int!)
        #   common denom becomes curK * q_pow * K_step!
        prevA, prevD, prevK = curA, curD, curK
        inA = [v * q_pow for v in curA]
        inD = [v * q_pow for v in curD]
        inF = p_pow * F1 * curK
        nxtA, nxtD, K_step = step_dp1_exact(inA, inD, inF, cuts[k], n)
        curA, curD, curK = nxtA, nxtD, curK * q_pow * K_step
        p_pow *= p
        q_pow *= q_

    h = Fr(3, 4 * n)
    main = (h / 2) * Fr(sum(curA) + sum(curD), curK)
    VN = Fr(0)
    if kind == "apex":
        VN = notch_dp1_exact(prevA, prevD, prevK, cuts[-1], n, M=M_sub)

    rhs = (lam ** (K_depth + 1)) * F1
    if main + VN < rhs:
        return False, f"(S_{K_depth}) fails ratio {float((main + VN) / rhs):.10f}"

    c_lo, c_up, c2_hi = c_bounds(lam)
    if not (c2_hi < tg * tg):
        return False, f"(C) fails: C <= {float(c_up):.13f} is not < {target}"

    return True, (
        f"DP1 K={K_depth} n={n} lambda={lam} "
        f"(M) min_ratio={worst[0]/worst[1]:.10f}@{worst[2]} "
        f"(S_{K_depth}) ratio={float((main+VN)/rhs):.10f} "
        f"notch_share={float(VN/(main+VN)):.6f} "
        f"C<={float(c_up):.13f} < {target}"
    )


if __name__ == "__main__":
    t0 = time.time()
    if len(sys.argv) != 3:
        print("usage: verify_dp1.py cert.json target")
        sys.exit(2)
    with open(sys.argv[1], encoding="utf-8") as fh:
        J = json.load(fh)
    ok, msg = verify(J, sys.argv[2])
    print(("PASS " if ok else "FAIL ") + msg)
    print(f"wall {time.time() - t0:.2f}s")
    sys.exit(0 if ok else 1)
