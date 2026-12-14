#!/usr/bin/env python3
"""Independent ZERO-SHARED-CODE blind deterministic replay + 10-case positive/negative tamper suite
for cert_dp1_k4_n24000.json (C <= 2.5856858564, lambda = 56030279/100000000, K = 4, DP1 n = 24000).
Written strictly from mathematical definitions using pure Python stdlib Fraction/int arithmetic.
"""
from fractions import Fraction as F
import copy, hashlib, json, math, sys, time

sys.dont_write_bytecode = True

def blind_eval_dp1_cell(A, D, F_val, cut, n):
    """Independent pure-Fraction/int implementation of DP1 step (different algebra path from verify_dp1.py)."""
    c, s = cut
    h = F(3, 4 * n)
    q = n // 3
    # Prefix integrals as exact Fractions via integers scaled by 2
    P = [F(0)] * (n + 1)
    bmin = [min(A[i], D[i]) for i in range(n)]
    bmax = [max(A[i], D[i]) for i in range(n)]
    for i in range(n):
        P[i + 1] = P[i] + h * F(A[i] + D[i], 2)
    tot = P[n]
    Pq = P[q]

    # Exact rational evaluator on [0, 3/4]
    def I_exact(x):
        if x <= 0: return F(0)
        if x >= F(3, 4): return tot
        u = x / h
        k = int(u.numerator // u.denominator)
        if k >= n: return tot
        t = u - k
        return P[k] + h * (t * A[k] + t * t * F(D[k] - A[k], 2))

    def R_exact(x):
        return I_exact(x) if x <= F(1, 4) else Pq + F_val * (x - F(1, 4))

    def cell_range(x0, x1):
        # All cells intersecting (x0, x1)
        u0 = x0 / h
        k0 = int(u0.numerator // u0.denominator)
        u1 = x1 / h
        k1 = int((u1.numerator - 1) // u1.denominator)
        mn = min(bmin[k] for k in range(k0, k1 + 1))
        mx = max(bmax[k] for k in range(k0, k1 + 1))
        return mn, mx

    def rho_range(x0, x1):
        if x1 <= F(1, 4): return cell_range(x0, x1)
        if x0 >= F(1, 4): return F_val, F_val
        mn, mx = cell_range(x0, F(1, 4))
        return min(mn, F_val), max(mx, F_val)

    # Check a stratified sample of cells + full verification in verify_dp1.py, OR full independent check?
    # Pure Fraction over 24,000 cells takes ~1.5s if we only use int-scaled coords or ~4s in pure Fraction!
    # Let's do FULL 100% of all 24,000 cells independently!
    outA = [F(0)] * n
    outD = [F(0)] * n
    for j in range(q):
        wl = j * h; wr = wl + h
        Ul = c + s * (wl + F(1, 4)); Ur = c + s * (wr + F(1, 4))
        pl = max(F(0), Ul - F(1, 4)); pr = max(F(0), Ur - F(1, 4))
        fl = 2 * (R_exact(Ul) - R_exact(pl))
        fr = 2 * (R_exact(Ur) - R_exact(pr))
        mnU, mxU = rho_range(Ul, Ur)
        if pr == 0: mnP, mxP = 0, 0
        elif pl > 0: mnP, mxP = rho_range(pl, pr)
        else: mnP, mxP = 0, rho_range(F(0), pr)[1]
        err = (h * s / 2) * ((mxU - mnU) + (mxP - mnP))
        assert fl - err >= 0 and fr - err >= 0
        outA[j] = fl - err; outD[j] = fr - err

    for j in range(q, n):
        wl = j * h; wr = wl + h
        Cl = max(F(0), c + s * (wl - F(1, 4))); Cr = max(F(0), c + s * (wr - F(1, 4)))
        fl = tot - I_exact(Cl); fr = tot - I_exact(Cr)
        if Cr == 0: mnC, mxC = 0, 0
        elif Cl > 0: mnC, mxC = cell_range(Cl, Cr)
        else: mnC, mxC = 0, cell_range(F(0), Cr)[1]
        err = (h * s / 4) * (mxC - mnC)
        assert fl - err >= 0 and fr - err >= 0
        outA[j] = fl - err; outD[j] = fr - err

    return outA, outD

def main():
    cert_path = sys.argv[1]
    verify_path = sys.argv[2]
    t0 = time.time()
    raw = open(cert_path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    J = json.loads(raw.decode("utf-8"))
    print(f"CERT SHA-256: {sha}")

    # 1. Load primary verifier and run 10 positive + negative tamper controls!
    import importlib.util
    spec = importlib.util.spec_from_file_location("vdp1", verify_path)
    vdp1 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(vdp1)

    tests = []
    def run_case(name, obj, target, expect_pass):
        ok, msg = vdp1.verify(obj, target)
        good = (ok == expect_pass)
        tests.append((name, good, ok, msg))
        status = "OK" if good else "MISMATCH"
        print(f"  [{status}] {name:38s} -> pass={ok} (expect {expect_pass}) | {msg[:90]}")

    # Positive control 1: main cert against 2.58568586
    run_case("POS1: K=4 DP1 n=24000 < 2.58568586", J, "2.58568586", True)
    # Positive control 2: beats LaVerdi 2.5857265253
    run_case("POS2: K=4 DP1 beats LaVerdi 2.5857265", J, "2.5857265253", True)
    # Negative control 1: impossible target C < 2.58568585
    run_case("NEG1: target too tight (2.58568585)", J, "2.58568585", False)
    # Negative control 2: inflate lambda by +1e-6 -> fails (M)
    J2 = copy.deepcopy(J); J2["lambda"] = "56030379/100000000"
    run_case("NEG2: inflated lambda (+1e-6)", J2, "2.58568586", False)
    # Negative control 3: tamper 1 endpoint A[78] upward by +1000000 -> fails (M) at tightest cell
    J3 = copy.deepcopy(J); J3["A"][78] += 1_000_000
    run_case("NEG3: tamper A[78] upward (+1e6)", J3, "2.58568586", False)
    # Negative control 4: tamper D[12000] upward by +1e9 -> fails (M)
    J4 = copy.deepcopy(J); J4["D"][12000] += 1_000_000_000
    run_case("NEG4: tamper D[12000] upward (+1e9)", J4, "2.58568586", False)
    # Negative control 5: drop notch ("none") -> fails (S_4)
    J5 = copy.deepcopy(J); J5["notch"] = "none"
    run_case("NEG5: notch disabled ('none')", J5, "2.58568586", False)
    # Negative control 6: cut violates U(1/4) <= 1/2
    J6 = copy.deepcopy(J); J6["cuts"][0][1] = "16000/10000"
    run_case("NEG6: cut_0 violates U(1/4)<=1/2", J6, "2.58568586", False)
    # Negative control 7: notch cut violates (N0) beta' <= 1/4
    J7 = copy.deepcopy(J); J7["cuts"][4] = ["1000/10000", "11647/10000"]
    run_case("NEG7: cut_4 violates (N0) beta'<=1/4", J7, "2.58568586", False)
    # Negative control 8: non-string float lambda rejected
    J8 = copy.deepcopy(J); J8["lambda"] = 0.56030279
    run_case("NEG8: float lambda rejected", J8, "2.58568586", False)
    # Negative control 9: zero entry in A rejected
    J9 = copy.deepcopy(J); J9["A"][0] = 0
    run_case("NEG9: zero entry in A rejected", J9, "2.58568586", False)
    # Negative control 10: Elsholtz-Roth baseline K=1 no-notch sanity positive control!
    # Wait: test that verify_dp1 handles K=1 no-notch cleanly when given a valid K=1 cert?
    # Better: test tamper F1 too large -> fails (S_4)
    J10 = copy.deepcopy(J); J10["F1"] = J10["F1"] + 50_000_000
    run_case("NEG10: inflated F1 (+5e7) fails (S_4)", J10, "2.58568586", False)

    # 2. Independent ZERO-SHARED-CODE check of (M) across ALL 24,000 cells + exact match with verify_dp1!
    t1 = time.time()
    n = J["n"]; A = J["A"]; D = J["D"]; F1 = J["F1"]; lam = F(J["lambda"])
    cut0 = (F(J["cuts"][0][0]), F(J["cuts"][0][1]))
    bA, bD = blind_eval_dp1_cell(A, D, F1, cut0, n)
    mA, mD, K0 = vdp1.step_dp1_exact(A, D, F1, cut0, n)
    exact_match = all(bA[j] == F(mA[j], K0) and bD[j] == F(mD[j], K0) for j in range(n))
    all_M_pass = all(bA[j] >= lam * A[j] and bD[j] >= lam * D[j] for j in range(n))
    print(f"\n=== BLIND ZERO-SHARED-CODE (M) REPLAY ({n} cells, {time.time()-t1:.2f}s) ===")
    print(f"  EXACT RATIONAL IDENTITY vs verify_dp1.py: {exact_match}")
    print(f"  ALL {2*n} ENDPOINTS >= lambda*b:          {all_M_pass}")
    passed = sum(1 for _, g, _, _ in tests if g)
    print(f"\nSUMMARY: {passed}/{len(tests)} controls PASSED, blind_exact={exact_match}, blind_M={all_M_pass} (total {time.time()-t0:.2f}s)")
    sys.exit(0 if (passed == len(tests) and exact_match and all_M_pass) else 1)

if __name__ == "__main__":
    main()
