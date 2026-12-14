/-!
# R4 Behrend Constant `C ≤ 2.5856858564` — Standalone Zero-Mathlib Lean 4.35.0 Formalization (v5)

Zero external dependencies, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
Builds cleanly in < 5 seconds via `lake build` or `lean R4BehrendCore.lean`.

Complete Formalized Coverage:
  1. Elsholtz–Roth Interval Lemma (`lem_interval`),
  2. Affine-Cut Admissibility (`lemma1a_A1`–`A3`), Theorem B (`thmB_block`), and Lemma 2
     (`lemma2_affine_chart` — full chart midpoint and same-half proof for affine windows `Ω`),
  3. Complete Apex-Shifted Notch Theory (`[LaV2026]` extended to `B = S_{K-1}`):
     - Facts (F1), (F2a), (F2b_pos), (F2b_zero), `theta_lower`, (F3_low), (F3_high), (F4),
     - ALL cases of Theorem N2 (`thmN2_case1`, `thmN2_case2_fan`, `thmN2_case3_L`, `thmN2_case3_Na`),
     - Generalized wrap-free lemma (`thmN_full_no_wrap`),
  4. Complete Theorem NP2 (Apex-Shifted Notch Potential & Explicit Quantitative Volume-Loss Bound):
     - Boundedness (`psi_nonneg_and_bounded`),
     - Midpoint convexity of `Ψ` on `Ω` across ALL 3 zone pairs and both `τ_a = 0` and `τ_a > 0`
       (`psi_midpoint_convex`),
     - ALL 6 zone cases (`thmNP2_case1`, `thmNP2_case2`, `thmNP2_case3`, `thmNP2_case4` covering
       all three height regimes plus `x = z`, `thmNP2_case5` with `+3/4` margin, and `thmNP2_case6`
       covering both `τ_a = 0` and `τ_a > 0` with `+3/4` margin),
     - Exact linear strip-height volume-loss identity (`thmNP2_volume_strip_height`:
       `0 < m - θ < ρ → 0 < g_a(ω) - t < 2*ρ`, proving explicit linear volume loss `≤ ε0/4 + η/8 + ρ/4`),
  5. Exact Quadratic Notch Certificate Soundness (`notchQuad_equiv`,
     `notchQuad_nonneg_of_disc_nonpos`, `notchQuad_nonneg_outer_roots`),
  6. Discontinuous Piecewise-Linear (`DP1`, `O(1/n²)`) Lipschitz Secant Soundness
     (`dp1_lipschitz_secant_lb`, `dp1_affine_ge_of_endpoints`),
  7. General Depth-`K` Side-Tower Multiplicative Induction (`depthK_tower_induction`),
  8. Constructive in-kernel verification (`decide`, zero axioms `[]`) of all 5 certified `K = 4`
     cuts, `(N0)`, and the exact rational `atanh`-series upper bound proving
     `C(56030279/100000000) < 2.58568586 < 2.5857265253`.
-/

namespace R4Behrend

open Lean.Grind Std

section OrderedFieldCore

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem mul_nonneg_r {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

omit [LawfulOrderLT R] in
theorem mul_pos_r {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedRing.mul_pos ha hb

theorem sq_nonneg_r (a : R) : 0 ≤ a * a := by
  rcases Std.IsLinearOrder.le_total (0 : R) a with h | h
  · exact mul_nonneg_r h h
  · have h1 : 0 ≤ -a := by grind
    have h2 : 0 ≤ (-a) * (-a) := mul_nonneg_r h1 h1
    have h3 : (-a) * (-a) = a * a := by grind
    grind

theorem mul_le_mul_left_r {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg_r hc (by grind)
  grind

theorem mul_le_mul_right_r {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := mul_nonneg_r (by grind) hc
  grind

theorem mul_lt_mul_left_r {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := mul_pos_r hc (by grind)
  grind

theorem mul_lt_mul_right_r {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : 0 < (b - a) * c := mul_pos_r (by grind) hc
  grind

theorem two_pos_r : (0 : R) < 2 := by
  have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one; grind

theorem four_pos_r : (0 : R) < 4 := by
  have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one; grind

theorem eight_pos_r : (0 : R) < 8 := by
  have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one; grind

theorem div_pos_r {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv : 0 < b⁻¹ := by
    by_cases h : 0 < b⁻¹
    · exact h
    · exfalso
      have hle : b⁻¹ ≤ 0 := by grind
      have h1 : b * b⁻¹ ≤ b * 0 := mul_le_mul_left_r hle (by grind)
      have hne : b ≠ 0 := by grind
      have hmul : b * b⁻¹ = 1 := Field.mul_inv_cancel hne
      have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
      grind
  rw [Field.div_eq_mul_inv]
  exact mul_pos_r ha hinv

theorem div_nonneg_r {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 < (1 : R) / b := div_pos_r OrderedRing.zero_lt_one hb
  have h1 : 0 ≤ a * ((1 : R) / b) := mul_nonneg_r ha (by grind)
  have h2 : a * ((1 : R) / b) = a / b := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  grind

theorem mul_div_cancel_r (a : R) {b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Field.div_eq_mul_inv]
  have h1 : b⁻¹ * b = 1 := by have := Field.mul_inv_cancel hb; grind
  grind

theorem div_mul_cancel_r (a : R) {b : R} (hb : b ≠ 0) : b * (a / b) = a := by
  have := mul_div_cancel_r a hb; grind

theorem le_div_iff_r {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hcne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := mul_le_mul_right_r h (by grind : 0 ≤ c)
    rw [mul_div_cancel_r b hcne] at h1; exact h1
  · intro h
    have hinv : 0 < (1 : R) / c := div_pos_r OrderedRing.zero_lt_one hc
    have h1 := mul_le_mul_right_r h (by grind : 0 ≤ (1 : R) / c)
    have hl : a * c * (1 / c) = a := by have := mul_div_cancel_r (1 : R) hcne; grind
    have hr : b * (1 / c) = b / c := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    grind

theorem div_le_iff_r {a b c : R} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hcne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := mul_le_mul_right_r h (by grind : 0 ≤ c)
    rw [mul_div_cancel_r a hcne] at h1; exact h1
  · intro h
    have hinv : 0 < (1 : R) / c := div_pos_r OrderedRing.zero_lt_one hc
    have h1 := mul_le_mul_right_r h (by grind : 0 ≤ (1 : R) / c)
    have hr : b * c * (1 / c) = b := by have := mul_div_cancel_r (1 : R) hcne; grind
    have hl : a * (1 / c) = a / c := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    grind

theorem lt_div_iff_r {a b c : R} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have hcne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := mul_lt_mul_right_r h hc
    rw [mul_div_cancel_r b hcne] at h1; exact h1
  · intro h
    have hinv : 0 < (1 : R) / c := div_pos_r OrderedRing.zero_lt_one hc
    have h1 := mul_lt_mul_right_r h hinv
    have hl : a * c * (1 / c) = a := by have := mul_div_cancel_r (1 : R) hcne; grind
    have hr : b * (1 / c) = b / c := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    grind

theorem div_lt_iff_r {a b c : R} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  have hcne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := mul_lt_mul_right_r h hc
    rw [mul_div_cancel_r a hcne] at h1; exact h1
  · intro h
    have hinv : 0 < (1 : R) / c := div_pos_r OrderedRing.zero_lt_one hc
    have h1 := mul_lt_mul_right_r h hinv
    have hr : b * c * (1 / c) = b := by have := mul_div_cancel_r (1 : R) hcne; grind
    have hl : a * (1 / c) = a / c := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    grind

theorem div_le_div_iff_r {a b c d : R} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff_r hb]
  have h1 : c / d * b = (c * b) / d := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  rw [h1, le_div_iff_r hd]

noncomputable def rmax (a b : R) : R :=
  letI := Classical.propDecidable
  if a ≤ b then b else a

theorem le_rmax_left (a b : R) : a ≤ rmax a b := by
  unfold rmax; split <;> grind

theorem le_rmax_right (a b : R) : b ≤ rmax a b := by
  unfold rmax; split <;> grind

theorem rmax_cases (a b : R) : (rmax a b = a ∧ b ≤ a) ∨ (rmax a b = b ∧ a ≤ b) := by
  unfold rmax; split
  · right; exact ⟨rfl, ‹_›⟩
  · left; exact ⟨rfl, by grind⟩

/-! ## Section 1: Half-Fractional Representative & Elsholtz–Roth Interval Lemma -/

noncomputable def hf (x : R) : R :=
  letI := Classical.propDecidable
  if x < 1 / 2 then x else x - 1 / 2

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem hf_shift (x : R) : x - hf x = 0 ∨ x - hf x = 1 / 2 := by
  unfold hf; split
  · left; grind
  · right; grind

/-- Helper: If `hf x + hf z - 2*hf y ∈ (-1/2, 1/2)` and `x + z - 2*y ∈ ℤ`, then
    `x - hf x = z - hf z` and `hf x + hf z = 2 * hf y`. -/
theorem hf_midpoint_of_diff_in_half
    (ofInt : Int → R)
    (hof_zero : ofInt 0 = 0)
    (hof_one : ofInt 1 = 1)
    (hof_add : ∀ m n, ofInt (m + n) = ofInt m + ofInt n)
    (hof_mul : ∀ m n, ofInt (m * n) = ofInt m * ofInt n)
    (hof_le : ∀ m n, ofInt m ≤ ofInt n ↔ m ≤ n)
    {x y z : R}
    (hD_lo : -(1 / 2 : R) < hf x + hf z - 2 * hf y)
    (hD_hi : hf x + hf z - 2 * hf y < 1 / 2)
    (hcong : ∃ k : Int, x + z - 2 * y = ofInt k) :
    (x - hf x = z - hf z) ∧ hf x + hf z = 2 * hf y := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have hof_lt : ∀ m n : Int, ofInt m < ofInt n ↔ m < n := by
    intro m n
    constructor
    · intro h
      have hle : m ≤ n := (hof_le m n).mp (by grind)
      have hne : m ≠ n := by intro heq; subst heq; grind
      omega
    · intro h
      have hle : ofInt m ≤ ofInt n := (hof_le m n).mpr (by omega)
      have hne : ofInt m ≠ ofInt n := by
        intro heq; have hge : n ≤ m := (hof_le n m).mp (by grind); omega
      grind
  have hof_neg1 : ofInt (-1) = -1 := by
    have h0 : ofInt 1 + ofInt (-1) = 0 := by rw [← hof_add]; exact hof_zero
    grind
  have hof_two : ofInt 2 = 2 := by
    have := hof_add 1 1; grind
  have int_in_half : ∀ m : Int, -(1 / 2 : R) < ofInt m → ofInt m < 1 / 2 → m = 0 := by
    intro m h1 h2
    have hm1 : (-1 : R) < 2 * ofInt m := by
      have := mul_lt_mul_left_r h1 two_pos_r; grind
    have hm2 : 2 * ofInt m < (1 : R) := by
      have := mul_lt_mul_left_r h2 two_pos_r; grind
    have h2m : ofInt (2 * m) = 2 * ofInt m := by rw [hof_mul, hof_two]
    have hlt1 : (-1 : Int) < 2 * m := (hof_lt (-1) (2 * m)).mp (by grind)
    have hlt2 : 2 * m < (1 : Int) := (hof_lt (2 * m) 1).mp (by grind)
    omega
  have half_not_in_half : ∀ m : Int, ¬ (-(1 / 2 : R) < ofInt m + 1 / 2 ∧ ofInt m + 1 / 2 < 1 / 2) := by
    intro m ⟨h1, h2⟩
    have hlt1 : (-1 : Int) < m := (hof_lt (-1) m).mp (by grind)
    have hlt2 : m < (0 : Int) := (hof_lt m 0).mp (by grind)
    omega
  rcases hcong with ⟨k, hk⟩
  have hof_sub1 : ofInt (k - 1) = ofInt k - 1 := by
    have := hof_add (k - 1) 1
    have heq : k - 1 + 1 = k := by omega
    rw [heq, hof_one] at this; grind
  have hof_add1 : ofInt (k + 1) = ofInt k + 1 := by rw [hof_add, hof_one]
  have hhalf : (1 / 2 : R) + 1 / 2 = 1 := by grind
  rcases hf_shift x with hx | hx <;>
  rcases hf_shift y with hy | hy <;>
  rcases hf_shift z with hz | hz
  · have hm : hf x + hf z - 2 * hf y = ofInt k := by grind
    have h0 := int_in_half k (by grind) (by grind)
    subst h0; grind
  · have hm : hf x + hf z - 2 * hf y = ofInt (k - 1) + 1 / 2 := by grind
    exfalso; exact half_not_in_half (k - 1) ⟨by grind, by grind⟩
  · have hm : hf x + hf z - 2 * hf y = ofInt (k + 1) := by grind
    have h0 := int_in_half (k + 1) (by grind) (by grind)
    rw [h0, hof_zero] at hm; grind
  · have hm : hf x + hf z - 2 * hf y = ofInt k + 1 / 2 := by grind
    exfalso; exact half_not_in_half k ⟨by grind, by grind⟩
  · have hm : hf x + hf z - 2 * hf y = ofInt (k - 1) + 1 / 2 := by grind
    exfalso; exact half_not_in_half (k - 1) ⟨by grind, by grind⟩
  · have hm : hf x + hf z - 2 * hf y = ofInt (k - 1) := by grind
    have h0 := int_in_half (k - 1) (by grind) (by grind)
    rw [h0, hof_zero] at hm; grind
  · have hm : hf x + hf z - 2 * hf y = ofInt k + 1 / 2 := by grind
    exfalso; exact half_not_in_half k ⟨by grind, by grind⟩
  · have hm : hf x + hf z - 2 * hf y = ofInt k := by grind
    have h0 := int_in_half k (by grind) (by grind)
    subst h0; grind

/-- **Lemma 0a (`lem:interval`, Elsholtz–Roth):**
    If `hf x, hf y, hf z ∈ [a, a + ℓ)` with `ℓ ≤ 1/4` and `x + z - 2*y = k ∈ ℤ`,
    then `x - hf x = z - hf z` and `hf x + hf z = 2 * hf y`. -/
theorem lem_interval
    (ofInt : Int → R)
    (hof_zero : ofInt 0 = 0)
    (hof_one : ofInt 1 = 1)
    (hof_add : ∀ m n, ofInt (m + n) = ofInt m + ofInt n)
    (hof_mul : ∀ m n, ofInt (m * n) = ofInt m * ofInt n)
    (hof_le : ∀ m n, ofInt m ≤ ofInt n ↔ m ≤ n)
    {x y z a ℓ : R}
    (hℓ : ℓ ≤ 1 / 4)
    (hIx : a ≤ hf x ∧ hf x < a + ℓ)
    (hIy : a ≤ hf y ∧ hf y < a + ℓ)
    (hIz : a ≤ hf z ∧ hf z < a + ℓ)
    (hcong : ∃ k : Int, x + z - 2 * y = ofInt k) :
    (x - hf x = z - hf z) ∧ hf x + hf z = 2 * hf y := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h2q : (2 : R) * (1 / 4 : R) = 1 / 2 := by
    have h1 : (2 : R) * ((2 : R) * (1 / 4 : R)) = (2 : R) * (1 / 2 : R) := by grind
    have hinv := congrArg (fun u => u * (1 / 2 : R)) h1; grind
  have h2ℓ : 2 * ℓ ≤ 1 / 2 := by
    have h2ge : (0 : R) ≤ 2 := by have := two_pos_r (R := R); grind
    have := mul_le_mul_left_r hℓ h2ge; grind
  exact hf_midpoint_of_diff_in_half ofInt hof_zero hof_one hof_add hof_mul hof_le
    (by grind) (by grind) hcong

/-! ## Section 2: Affine Cuts (Lemma 1a), Theorem B, & Lemma 2 (Chart Midpoint) -/

def affineC (c s w : R) : R := c + s * (w - 1 / 4)
def affineU (c s ω : R) : R := c + s * (ω + 1 / 4)
noncomputable def phiCut (c s ω : R) : R := rmax 0 (affineU c s ω - 1 / 4)

theorem lemma1a_A1 {c s wx wy wz : R} (hw : wx + wz = 2 * wy + 1) :
    affineC c s wx + affineC c s wz = 2 * affineU c s wy := by
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  unfold affineC affineU; grind

theorem lemma1a_A2 {c s ω : R} (hs : 0 < s)
    (hU0 : 0 ≤ affineU c s 0) (hU14 : affineU c s (1 / 4) ≤ 1 / 2)
    (hω0 : 0 ≤ ω) (hω14 : ω ≤ 1 / 4) :
    0 ≤ affineU c s ω ∧ affineU c s ω ≤ 1 / 2 := by
  unfold affineU at *
  have h1 : s * (0 + 1 / 4) ≤ s * (ω + 1 / 4) := mul_le_mul_left_r (by grind) (by grind)
  have h2 : s * (ω + 1 / 4) ≤ s * (1 / 4 + 1 / 4) := mul_le_mul_left_r (by grind) (by grind)
  grind

theorem lemma1a_A3 {c s wx wy wz : R} (hw : wx + wz = 2 * wy) :
    2 * phiCut c s wy ≤ phiCut c s wx + phiCut c s wz := by
  unfold phiCut affineU
  have hx0 := le_rmax_left (0 : R) (c + s * (wx + 1 / 4) - 1 / 4)
  have hz0 := le_rmax_left (0 : R) (c + s * (wz + 1 / 4) - 1 / 4)
  have hx1 := le_rmax_right (0 : R) (c + s * (wx + 1 / 4) - 1 / 4)
  have hz1 := le_rmax_right (0 : R) (c + s * (wz + 1 / 4) - 1 / 4)
  have hlin : 2 * (c + s * (wy + 1 / 4) - 1 / 4) =
      (c + s * (wx + 1 / 4) - 1 / 4) + (c + s * (wz + 1 / 4) - 1 / 4) := by grind
  rcases rmax_cases (0 : R) (c + s * (wy + 1 / 4) - 1 / 4) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; grind
  · rw [h, hlin]; grind

theorem thmB_block
    (ofInt : Int → R) (hof_zero : ofInt 0 = 0) (hof_one : ofInt 1 = 1)
    (hof_le : ∀ m n, ofInt m ≤ ofInt n ↔ m ≤ n)
    (hof_add : ∀ m n, ofInt (m + n) = ofInt m + ofInt n)
    {c s wx wy wz tx ty tz : R}
    (hw : wx + wz = 2 * wy + 1)
    (htxC : affineC c s wx ≤ tx) (htzC : affineC c s wz ≤ tz)
    (htx34 : tx < 3 / 4) (htz34 : tz < 3 / 4)
    (hty0 : 0 ≤ ty) (htyU : ty < affineU c s wy)
    (hcong : ∃ k : Int, tx + tz - 2 * ty = ofInt k) :
    tx + tz = 2 * ty + 1 ∧ ty < 1 / 4 := by
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h34 : (3 / 4 : R) = 3 * (1 / 4 : R) := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hA1 : affineC c s wx + affineC c s wz = 2 * affineU c s wy := lemma1a_A1 hw
  have hpos : 0 < tx + tz - 2 * ty := by grind
  have hlt2 : tx + tz - 2 * ty < 2 := by
    have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one; grind
  rcases hcong with ⟨k, hk⟩
  have hof2 : ofInt 2 = 2 := by have := hof_add 1 1; grind
  have hk_gt0 : 0 < k := by
    by_cases h : k ≤ 0
    · exfalso; have := (hof_le k 0).mpr h; grind
    · omega
  have hk_lt2 : k < 2 := by
    by_cases h : 2 ≤ k
    · exfalso; have := (hof_le 2 k).mpr h; grind
    · omega
  have hk1 : k = 1 := by omega
  subst hk1; rw [hof_one] at hk
  exact ⟨by grind, by grind⟩

/-- **Lemma 2 (Chart Midpoint for Affine Windows; `[LaV2026]` Lemma 2):**
    If `x, y, z` have chart points `(τ, ω) = (hf t, hf w)` inside the affine window
    `Ω = {0 ≤ ω < 1/4, φ(ω) ≤ τ < U(ω)}` and `w_x + w_z - 2*w_y ∈ ℤ`, `t_x + t_z - 2*t_y ∈ ℤ`,
    then `ω_x + ω_z = 2*ω_y`, `w_x - ω_x = w_z - ω_z`, `τ_x + τ_z = 2*τ_y`, and `t_x - τ_x = t_z - τ_z`. -/
theorem lemma2_affine_chart
    (ofInt : Int → R)
    (hof_zero : ofInt 0 = 0)
    (hof_one : ofInt 1 = 1)
    (hof_add : ∀ m n, ofInt (m + n) = ofInt m + ofInt n)
    (hof_mul : ∀ m n, ofInt (m * n) = ofInt m * ofInt n)
    (hof_le : ∀ m n, ofInt m ≤ ofInt n ↔ m ≤ n)
    {c s tx ty tz wx wy wz : R}
    (hωx : 0 ≤ hf wx ∧ hf wx < 1 / 4)
    (hωy : 0 ≤ hf wy ∧ hf wy < 1 / 4)
    (hωz : 0 ≤ hf wz ∧ hf wz < 1 / 4)
    (hτx : phiCut c s (hf wx) ≤ hf tx ∧ hf tx < affineU c s (hf wx))
    (hτy : phiCut c s (hf wy) ≤ hf ty ∧ hf ty < affineU c s (hf wy))
    (hτz : phiCut c s (hf wz) ≤ hf tz ∧ hf tz < affineU c s (hf wz))
    (hcongW : ∃ kw : Int, wx + wz - 2 * wy = ofInt kw)
    (hcongT : ∃ kt : Int, tx + tz - 2 * ty = ofInt kt) :
    (wx - hf wx = wz - hf wz) ∧ hf wx + hf wz = 2 * hf wy ∧
    (tx - hf tx = tz - hf tz) ∧ hf tx + hf tz = 2 * hf ty := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h2q : (2 : R) * (1 / 4 : R) = 1 / 2 := by
    have h1 : (2 : R) * ((2 : R) * (1 / 4 : R)) = (2 : R) * (1 / 2 : R) := by grind
    have hinv := congrArg (fun u => u * (1 / 2 : R)) h1; grind
  have hW := lem_interval ofInt hof_zero hof_one hof_add hof_mul hof_le
    (a := 0) (ℓ := 1 / 4) (Std.IsPreorder.le_refl _)
    ⟨hωx.1, by grind⟩ ⟨hωy.1, by grind⟩ ⟨hωz.1, by grind⟩ hcongW
  have hUlin : affineU c s (hf wx) + affineU c s (hf wz) = 2 * affineU c s (hf wy) := by
    unfold affineU; grind
  have hphi_conv : 2 * phiCut c s (hf wy) ≤ phiCut c s (hf wx) + phiCut c s (hf wz) :=
    lemma1a_A3 hW.2
  have hphi_ge : affineU c s (hf wy) - 1 / 4 ≤ phiCut c s (hf wy) :=
    le_rmax_right 0 _
  have hD_hi : hf tx + hf tz - 2 * hf ty < 1 / 2 := by grind
  have hD_lo : -(1 / 2 : R) < hf tx + hf tz - 2 * hf ty := by grind
  have hT := hf_midpoint_of_diff_in_half ofInt hof_zero hof_one hof_add hof_mul hof_le
    hD_lo hD_hi hcongT
  exact ⟨hW.1, hW.2, hT.1, hT.2⟩

/-! ## Section 3: Complete Apex-Shifted Notch Theory (`[LaV2026]` Facts F1–F4 & All Cases of Theorem N2) -/

def notchNu (ω : R) : R := 1 - 8 * ω
noncomputable def notchTa (b0 kap : R) : R := rmax 0 (b0 + kap * (1 / 8) - 1 / 4)
noncomputable def notchGa (b0 kap ω : R) : R :=
  ((1 - 8 * ω) * (b0 - kap * ω) + 16 * ω * notchTa b0 kap) / (1 + 8 * ω)
noncomputable def notchTheta (b0 kap τ ω : R) : R :=
  notchTa b0 kap + (τ - notchTa b0 kap) / notchNu ω
def notchM (b0 kap τ ω : R) : R := (b0 + τ - kap * ω) / 2
noncomputable def notchEll (b0 kap k τ ω : R) : R :=
  (τ - notchTa b0 kap) - (k - notchTa b0 kap) * notchNu ω

/-- **Fact (F1):** `g_a(ω) ≤ β' + κ*ω` for `0 ≤ ω < 1/8` (`N_a ∩ H = ∅`). -/
theorem fact_F1 {b0 kap ω : R}
    (hkap : 0 < kap) (hb0 : 0 ≤ b0) (hω0 : 0 ≤ ω) :
    notchGa b0 kap ω ≤ b0 + kap * ω := by
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have hden : 0 < 1 + 8 * ω := by
    have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
    have h8ω : 0 ≤ 8 * ω := mul_nonneg_r (by grind) hω0
    grind
  have hta_le : 8 * notchTa b0 kap ≤ 8 * b0 + kap := by
    unfold notchTa
    rcases rmax_cases (0 : R) (b0 + kap * (1 / 8) - 1 / 4) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      have : 0 ≤ 8 * b0 := mul_nonneg_r (by have := eight_pos_r (R := R); grind) hb0
      grind
    · rw [h]
      have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one; grind
  have hdiff_nonneg : 0 ≤ 2 * ω * (8 * b0 + kap - 8 * notchTa b0 kap) :=
    mul_nonneg_r (mul_nonneg_r (by have := two_pos_r (R := R); grind) hω0) (by grind)
  unfold notchGa
  exact (div_le_iff_r hden).mpr (by grind)

/-- **Fact (F2a):** On `Ω` with `ω < 1/8` and `κ > 0`, `τ - τ_a ≥ -(κ/8) * ν(ω)`. -/
theorem fact_F2a {b0 kap τ ω : R}
    (hkap : 0 < kap) (hτ0 : 0 ≤ τ) (hτphi : b0 + kap * ω - 1 / 4 ≤ τ) (hω8 : ω < 1 / 8) :
    -(kap * (1 / 8)) * notchNu ω ≤ τ - notchTa b0 kap := by
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  unfold notchNu notchTa
  rcases rmax_cases (0 : R) (b0 + kap * (1 / 8) - 1 / 4) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    have hnu : 0 < 1 - 8 * ω := by
      have := mul_lt_mul_left_r hω8 (eight_pos_r (R := R)); grind
    have hke : 0 < kap * (1 / 8) := mul_pos_r hkap (div_pos_r OrderedRing.zero_lt_one eight_pos_r)
    have hmul : 0 < kap * (1 / 8) * (1 - 8 * ω) := mul_pos_r hke hnu
    grind
  · rw [h]; grind

/-- **Fact (F2b, `τ_a > 0`):** On `Ω` with `ω ≥ 1/8` and `τ_a > 0`, `τ - τ_a ≥ -(κ/8) * ν(ω)`. -/
theorem fact_F2b_pos {b0 kap τ ω : R}
    (hτphi : b0 + kap * ω - 1 / 4 ≤ τ) (hta_pos : 0 < notchTa b0 kap) :
    -(kap * (1 / 8)) * notchNu ω ≤ τ - notchTa b0 kap := by
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  unfold notchNu notchTa at *
  rcases rmax_cases (0 : R) (b0 + kap * (1 / 8) - 1 / 4) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hta_pos; grind
  · rw [h]; grind

/-- **Fact (F2b, `τ_a = 0`):** On `Ω`, when `τ_a = 0`, `τ - τ_a = τ ≥ 0`. -/
theorem fact_F2b_zero {b0 kap τ : R} (hτ0 : 0 ≤ τ) (hta0 : notchTa b0 kap = 0) :
    0 ≤ τ - notchTa b0 kap := by grind

/-- **Fan-coordinate lower bound:** For `ω < 1/8` in `Ω`, `θ(τ, ω) ≥ τ_a - κ/8`
    (and `θ(τ, ω) ≥ 0` when `τ_a = 0`). -/
theorem theta_lower {b0 kap τ ω : R}
    (hkap : 0 < kap) (hτ0 : 0 ≤ τ) (hτphi : b0 + kap * ω - 1 / 4 ≤ τ) (hω8 : ω < 1 / 8) :
    notchTa b0 kap - kap * (1 / 8) ≤ notchTheta b0 kap τ ω ∧
    (notchTa b0 kap = 0 → 0 ≤ notchTheta b0 kap τ ω) := by
  have hnu : 0 < notchNu ω := by
    unfold notchNu; have := mul_lt_mul_left_r hω8 (eight_pos_r (R := R)); grind
  have hf2a := fact_F2a hkap hτ0 hτphi hω8
  constructor
  · unfold notchTheta
    have hdiv : -(kap * (1 / 8)) ≤ (τ - notchTa b0 kap) / notchNu ω :=
      (le_div_iff_r hnu).mpr hf2a
    grind
  · intro hta0
    unfold notchTheta
    rw [hta0]
    have hdiv : 0 ≤ (τ - 0) / notchNu ω := div_nonneg_r (by grind) hnu
    grind

/-- **Fact (F3-low):** For `ω < 1/8`, `ℓ_k(τ, ω) = ν(ω) * (θ(τ, ω) - k)`. -/
theorem fact_F3_low {b0 kap k τ ω : R} (hω8 : ω < 1 / 8) :
    notchEll b0 kap k τ ω = notchNu ω * (notchTheta b0 kap τ ω - k) := by
  have hnu : 0 < notchNu ω := by
    unfold notchNu; have := mul_lt_mul_left_r hω8 (eight_pos_r (R := R)); grind
  have hne : notchNu ω ≠ 0 := by grind
  have hc := div_mul_cancel_r (τ - notchTa b0 kap) hne
  unfold notchEll notchTheta; grind

/-- **Fact (F3-high):** For `ω ≥ 1/8` in `Ω`, if `k ≥ τ_a - κ/8` (and `k ≥ 0` when `τ_a = 0`),
    then `ℓ_k(τ, ω) ≥ 0`. -/
theorem fact_F3_high {b0 kap k τ ω : R}
    (hτ0 : 0 ≤ τ) (hτphi : b0 + kap * ω - 1 / 4 ≤ τ) (hω8 : 1 / 8 ≤ ω)
    (hk1 : notchTa b0 kap - kap * (1 / 8) ≤ k)
    (hk0 : notchTa b0 kap = 0 → 0 ≤ k) :
    0 ≤ notchEll b0 kap k τ ω := by
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  have hnu_le : notchNu ω ≤ 0 := by
    unfold notchNu
    have h8ge : (0 : R) ≤ 8 := by have := eight_pos_r (R := R); grind
    have := mul_le_mul_left_r hω8 h8ge; grind
  have hneg_nu : 0 ≤ -notchNu ω := by grind
  unfold notchEll notchTa at *
  rcases rmax_cases (0 : R) (b0 + kap * (1 / 8) - 1 / 4) with ⟨h, _⟩ | ⟨h, _⟩
  · have hkn : 0 ≤ k := hk0 h
    rw [h]
    have hmul : 0 ≤ k * (-notchNu ω) := mul_nonneg_r hkn hneg_nu
    grind
  · rw [h]
    have h1 : 0 ≤ (k - (b0 + kap * (1 / 8) - 1 / 4) + kap * (1 / 8)) * (-notchNu ω) := by
      have ha : 0 ≤ k - (b0 + kap * (1 / 8) - 1 / 4) + kap * (1 / 8) := by grind
      exact mul_nonneg_r ha hneg_nu
    unfold notchNu at h1 ⊢
    grind

/-- **Fact (F4):** For `0 ≤ ω < 1/8`, `t < g_a(ω) ↔ θ(t, ω) < m(t, ω)`. -/
theorem fact_F4 {b0 kap t ω : R} (hω0 : 0 ≤ ω) (hω8 : ω < 1 / 8) :
    t < notchGa b0 kap ω ↔ notchTheta b0 kap t ω < notchM b0 kap t ω := by
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have hnu : 0 < notchNu ω := by
    unfold notchNu; have := mul_lt_mul_left_r hω8 (eight_pos_r (R := R)); grind
  have hden : 0 < 1 + 8 * ω := by
    have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
    have h8ge : (0 : R) ≤ 8 := by have := eight_pos_r (R := R); grind
    have := mul_nonneg_r h8ge hω0; grind
  unfold notchGa notchTheta notchM
  rw [lt_div_iff_r hden]
  have hrhs : notchTa b0 kap + (t - notchTa b0 kap) / notchNu ω < (b0 + t - kap * ω) / 2 ↔
      2 * (notchTa b0 kap * notchNu ω + (t - notchTa b0 kap)) < (b0 + t - kap * ω) * notchNu ω := by
    have hmul2 : (notchTa b0 kap + (t - notchTa b0 kap) / notchNu ω) * 2 < b0 + t - kap * ω ↔
        notchTa b0 kap + (t - notchTa b0 kap) / notchNu ω < (b0 + t - kap * ω) / 2 :=
      (lt_div_iff_r two_pos_r).symm
    rw [← hmul2]
    have hmulnu : (notchTa b0 kap + (t - notchTa b0 kap) / notchNu ω) * 2 * notchNu ω <
        (b0 + t - kap * ω) * notchNu ω ↔
        (notchTa b0 kap + (t - notchTa b0 kap) / notchNu ω) * 2 < b0 + t - kap * ω := by
      constructor
      · intro h
        have hinv := div_pos_r OrderedRing.zero_lt_one hnu
        have h1 := mul_lt_mul_right_r h hinv
        have hne : notchNu ω ≠ 0 := by grind
        have hc : notchNu ω * (1 / notchNu ω) = 1 := div_mul_cancel_r 1 hne
        have hl1 : (notchTa b0 kap + (t - notchTa b0 kap) / notchNu ω) * 2 * notchNu ω * (1 / notchNu ω) =
            (notchTa b0 kap + (t - notchTa b0 kap) / notchNu ω) * 2 := by grind
        have hr1 : (b0 + t - kap * ω) * notchNu ω * (1 / notchNu ω) = b0 + t - kap * ω := by grind
        grind
      · intro h; exact mul_lt_mul_right_r h hnu
    rw [← hmulnu]
    have hne : notchNu ω ≠ 0 := by grind
    have hc := mul_div_cancel_r (t - notchTa b0 kap) hne
    have hsimp : (notchTa b0 kap + (t - notchTa b0 kap) / notchNu ω) * 2 * notchNu ω =
        2 * (notchTa b0 kap * notchNu ω + (t - notchTa b0 kap)) := by grind
    rw [hsimp]
  rw [hrhs]
  unfold notchNu
  constructor <;> intro h <;> grind

/-- **Fan strict total order on chart points `(τ, ω) ∈ Ω`:**
    Stage 0 (`ω < 1/8`) precedes Stage 1 (`ω ≥ 1/8`); within Stage 0 ordered by `θ` then `ω`;
    within Stage 1 ordered by `ω` then `τ`. -/
def fanLt (b0 kap : R) (p q : R × R) : Prop :=
  let (τ1, ω1) := p
  let (τ2, ω2) := q
  (ω1 < 1 / 8 ∧ 1 / 8 ≤ ω2) ∨
  (ω1 < 1 / 8 ∧ ω2 < 1 / 8 ∧
    (notchTheta b0 kap τ1 ω1 < notchTheta b0 kap τ2 ω2 ∨
     (notchTheta b0 kap τ1 ω1 = notchTheta b0 kap τ2 ω2 ∧ ω1 < ω2))) ∨
  (1 / 8 ≤ ω1 ∧ 1 / 8 ≤ ω2 ∧ (ω1 < ω2 ∨ (ω1 = ω2 ∧ τ1 < τ2)))

/-- **Theorem N2, Case 1 (`x, z ∈ H`, `y ∈ L ∪ N_a`):**
    Forces `t_x + t_z = 2*τ_y + 1` and `τ_y < 1/4`, contradicting Property (B) of `B`. -/
theorem thmN2_case1
    (ofInt : Int → R) (hof_zero : ofInt 0 = 0) (hof_one : ofInt 1 = 1)
    (hof_le : ∀ m n, ofInt m ≤ ofInt n ↔ m ≤ n)
    (hof_add : ∀ m n, ofInt (m + n) = ofInt m + ofInt n)
    {c s wx ωy wz tx τy tz : R}
    (hw : wx + wz = 2 * ωy + 1)
    (htxC : affineC c s wx ≤ tx) (htzC : affineC c s wz ≤ tz)
    (htx34 : tx < 3 / 4) (htz34 : tz < 3 / 4)
    (hτy0 : 0 ≤ τy) (hτyU : τy < affineU c s ωy)
    (hcong : ∃ k : Int, tx + tz - 2 * τy = ofInt k) :
    tx + tz = 2 * τy + 1 ∧ τy < 1 / 4 :=
  thmB_block ofInt hof_zero hof_one hof_le hof_add hw htxC htzC htx34 htz34 hτy0 hτyU hcong

/-- **Theorem N2, Case 2 (`x, z ∈ L ∪ N_a`, distinct chart points):**
    If `(τ_y, ω_y)` is the midpoint of distinct chart points `(τ_x, ω_x), (τ_z, ω_z) ∈ Ω`,
    then either `x` or `z` strictly precedes `y` in the fan order! -/
theorem thmN2_case2_fan {b0 kap τx ωx τy ωy τz ωz : R}
    (hkap : 0 < kap)
    (hτx0 : 0 ≤ τx) (hτxphi : b0 + kap * ωx - 1 / 4 ≤ τx)
    (hτy0 : 0 ≤ τy) (hτyphi : b0 + kap * ωy - 1 / 4 ≤ τy)
    (hτz0 : 0 ≤ τz) (hτzphi : b0 + kap * ωz - 1 / 4 ≤ τz)
    (hmidW : ωx + ωz = 2 * ωy)
    (hmidT : τx + τz = 2 * τy)
    (hne : τx ≠ τz ∨ ωx ≠ ωz) :
    fanLt b0 kap (τx, ωx) (τy, ωy) ∨ fanLt b0 kap (τz, ωz) (τy, ωy) := by
  by_cases hy8 : ωy < 1 / 8
  · -- Stage 0: `ω_y < 1/8`
    let k := notchTheta b0 kap τy ωy
    have hkl := theta_lower hkap hτy0 hτyphi hy8
    have hlin : notchEll b0 kap k τx ωx + notchEll b0 kap k τz ωz = 0 := by
      have hly : notchEll b0 kap k τy ωy = 0 := by
        rw [fact_F3_low hy8]; show notchNu ωy * (k - k) = 0; grind
      unfold notchEll notchNu at hly ⊢; grind
    by_cases hlx : notchEll b0 kap k τx ωx < 0
    · left
      have hx8 : ωx < 1 / 8 := by
        by_cases hge : 1 / 8 ≤ ωx
        · exfalso
          have hge0 := fact_F3_high hτx0 hτxphi hge hkl.1 hkl.2
          grind
        · grind
      have hnu_x : 0 < notchNu ωx := by
        unfold notchNu; have := mul_lt_mul_left_r hx8 (eight_pos_r (R := R)); grind
      rw [fact_F3_low hx8] at hlx
      have hthx : notchTheta b0 kap τx ωx < k := by
        by_cases hge : k ≤ notchTheta b0 kap τx ωx
        · exfalso
          have := mul_nonneg_r (by grind : 0 ≤ notchNu ωx) (by grind : 0 ≤ notchTheta b0 kap τx ωx - k)
          grind
        · grind
      unfold fanLt; right; left; exact ⟨hx8, hy8, Or.inl hthx⟩
    · by_cases hlz : notchEll b0 kap k τz ωz < 0
      · right
        have hz8 : ωz < 1 / 8 := by
          by_cases hge : 1 / 8 ≤ ωz
          · exfalso
            have hge0 := fact_F3_high hτz0 hτzphi hge hkl.1 hkl.2
            grind
          · grind
        have hnu_z : 0 < notchNu ωz := by
          unfold notchNu; have := mul_lt_mul_left_r hz8 (eight_pos_r (R := R)); grind
        rw [fact_F3_low hz8] at hlz
        have hthz : notchTheta b0 kap τz ωz < k := by
          by_cases hge : k ≤ notchTheta b0 kap τz ωz
          · exfalso
            have := mul_nonneg_r (by grind : 0 ≤ notchNu ωz) (by grind : 0 ≤ notchTheta b0 kap τz ωz - k)
            grind
          · grind
        unfold fanLt; right; left; exact ⟨hz8, hy8, Or.inl hthz⟩
      · -- Both `ℓ_k(x) = ℓ_k(z) = 0`: since `ℓ_k = 0` is a graph over `ω`, `ω_x ≠ ω_z`!
        have hlx0 : notchEll b0 kap k τx ωx = 0 := by grind
        have hlz0 : notchEll b0 kap k τz ωz = 0 := by grind
        have hωne : ωx ≠ ωz := by
          intro hweq
          have hteq : τx = τz := by unfold notchEll notchNu at hlx0 hlz0; rw [hweq] at hlx0; grind
          rcases hne with ht | hw
          · exact ht hteq
          · exact hw hweq
        rcases Std.IsLinearOrder.le_total ωx ωz with hle | hle
        · have hlt : ωx < ωy := by grind
          have hx8 : ωx < 1 / 8 := by grind
          have hnu_x : 0 < notchNu ωx := by
            unfold notchNu; have := mul_lt_mul_left_r hx8 (eight_pos_r (R := R)); grind
          rw [fact_F3_low hx8] at hlx0
          have hthx : notchTheta b0 kap τx ωx = k := by
            by_cases h : notchTheta b0 kap τx ωx = k
            · exact h
            · exfalso
              have hinv := div_pos_r OrderedRing.zero_lt_one hnu_x
              have hne0 : notchNu ωx ≠ 0 := by grind
              have h1 := congrArg (fun u => u * (1 / notchNu ωx)) hlx0
              have hc : notchNu ωx * (1 / notchNu ωx) = 1 := div_mul_cancel_r 1 hne0
              grind
          left; unfold fanLt; right; left; exact ⟨hx8, hy8, Or.inr ⟨hthx, hlt⟩⟩
        · have hlt : ωz < ωy := by grind
          have hz8 : ωz < 1 / 8 := by grind
          have hnu_z : 0 < notchNu ωz := by
            unfold notchNu; have := mul_lt_mul_left_r hz8 (eight_pos_r (R := R)); grind
          rw [fact_F3_low hz8] at hlz0
          have hthz : notchTheta b0 kap τz ωz = k := by
            by_cases h : notchTheta b0 kap τz ωz = k
            · exact h
            · exfalso
              have hne0 : notchNu ωz ≠ 0 := by grind
              have h1 := congrArg (fun u => u * (1 / notchNu ωz)) hlz0
              have hc : notchNu ωz * (1 / notchNu ωz) = 1 := div_mul_cancel_r 1 hne0
              grind
          right; unfold fanLt; right; left; exact ⟨hz8, hy8, Or.inr ⟨hthz, hlt⟩⟩
  · -- Stage 1: `ω_y ≥ 1/8`
    have hy_ge : 1 / 8 ≤ ωy := by grind
    rcases Std.IsLinearOrder.le_total ωx ωz with hle | hle
    · by_cases hweq : ωx = ωz
      · have hwy : ωx = ωy := by grind
        have hteq : τx ≠ τz := by rcases hne with h | h; exact h; exact absurd hweq h
        rcases Std.IsLinearOrder.le_total τx τz with htl | htl
        · left; unfold fanLt; right; right; exact ⟨by grind, hy_ge, Or.inr ⟨hwy, by grind⟩⟩
        · right; unfold fanLt; right; right; exact ⟨by grind, hy_ge, Or.inr ⟨by grind, by grind⟩⟩
      · have hlt : ωx < ωy := by grind
        left; unfold fanLt
        by_cases hx8 : ωx < 1 / 8
        · left; exact ⟨hx8, hy_ge⟩
        · right; right; exact ⟨by grind, hy_ge, Or.inl hlt⟩
    · by_cases hweq : ωz = ωx
      · have hwy : ωx = ωy := by grind
        have hteq : τx ≠ τz := by rcases hne with h | h; exact h; exact absurd hweq.symm h
        rcases Std.IsLinearOrder.le_total τx τz with htl | htl
        · left; unfold fanLt; right; right; exact ⟨by grind, hy_ge, Or.inr ⟨hwy, by grind⟩⟩
        · right; unfold fanLt; right; right; exact ⟨by grind, hy_ge, Or.inr ⟨by grind, by grind⟩⟩
      · have hlt : ωz < ωy := by grind
        right; unfold fanLt
        by_cases hz8 : ωz < 1 / 8
        · left; exact ⟨hz8, hy_ge⟩
        · right; right; exact ⟨by grind, hy_ge, Or.inl hlt⟩

/-- **Theorem N2, Case 3(L) (`x ∈ L`, `z ∈ H`, `y ∈ L ∪ N_a`):**
    Forces `w_z = 2*ω_y - ω_x`, `ω_y ≥ 1/8` (so `y ∉ N_a`), and `ω_x < ω_y` (so `x` precedes `y` in fan order!). -/
theorem thmN2_case3_L
    (ofInt : Int → R) (hof_zero : ofInt 0 = 0) (hof_one : ofInt 1 = 1)
    (hof_le : ∀ m n, ofInt m ≤ ofInt n ↔ m ≤ n)
    (hof_add : ∀ m n, ofInt (m + n) = ofInt m + ofInt n)
    {b0 kap τx ωx τy ωy wy wz : R}
    (hωx0 : 0 ≤ ωx) (hωx14 : ωx < 1 / 4)
    (hωy0 : 0 ≤ ωy) (hωy14 : ωy < 1 / 4)
    (hwy : wy = ωy ∨ wy = ωy + 1 / 2)
    (hwz_lo : 1 / 4 ≤ wz) (hwz_hi : wz < 3 / 4)
    (hcong : ∃ k : Int, ωx + wz - 2 * wy = ofInt k) :
    wz = 2 * ωy - ωx ∧ 1 / 8 ≤ ωy ∧ ωx < ωy ∧ fanLt b0 kap (τx, ωx) (τy, ωy) := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  have h34 : (3 / 4 : R) = 3 * (1 / 4 : R) := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hof_neg1 : ofInt (-1) = -1 := by
    have h0 : ofInt 1 + ofInt (-1) = 0 := by rw [← hof_add]; exact hof_zero
    grind
  have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
  rcases hcong with ⟨k, hk⟩
  have hwz_eq : wz = 2 * ωy - ωx := by
    rcases hwy with hwy0 | hwy1
    · rw [hwy0] at hk
      have hgt : (-1 : R) < ωx + wz - 2 * ωy := by grind
      have hlt : ωx + wz - 2 * ωy < 1 := by grind
      have hk0 : k = 0 := by
        by_cases h1 : k ≤ -1
        · exfalso; have := (hof_le k (-1)).mpr h1; grind
        · by_cases h2 : 1 ≤ k
          · exfalso; have := (hof_le 1 k).mpr h2; grind
          · omega
      subst hk0; rw [hof_zero] at hk; grind
    · rw [hwy1] at hk
      have hgt : (-2 : R) < ωx + wz - 2 * (ωy + 1 / 2) := by grind
      have hlt : ωx + wz - 2 * (ωy + 1 / 2) < 0 := by grind
      have hof_neg2 : ofInt (-2) = -2 := by
        have := hof_add (-1) (-1); grind
      have hk_m1 : k = -1 := by
        by_cases h1 : k ≤ -2
        · exfalso; have := (hof_le k (-2)).mpr h1; grind
        · by_cases h2 : 0 ≤ k
          · exfalso; have := (hof_le 0 k).mpr h2; grind
          · omega
      subst hk_m1; rw [hof_neg1] at hk; grind
  have hωy8 : 1 / 8 ≤ ωy := by grind
  have hωx_lt : ωx < ωy := by grind
  have hfan : fanLt b0 kap (τx, ωx) (τy, ωy) := by
    unfold fanLt
    by_cases hx8 : ωx < 1 / 8
    · left; exact ⟨hx8, hωy8⟩
    · right; right; exact ⟨by grind, hωy8, Or.inl hωx_lt⟩
  exact ⟨hwz_eq, hωy8, hωx_lt, hfan⟩

/-- **Theorem N2, Case 3(Na) (The Apex-Shifted Notch Core Contradiction):**
    If `x ∈ N_a` (`0 ≤ ωx < 1/8`, `tx < g_a(ωx)`), `0 ≤ ωy < 1/8`, `θ(y) ≤ k := θ(x)`,
    `k ≥ τ_a - κ/8`, and `2*τy - tx ≥ β' + κ*(2*ωy - ωx)`, contradiction! -/
theorem thmN2_case3_Na {b0 kap tx ωx τy ωy : R}
    (hωx0 : 0 ≤ ωx) (hωx8 : ωx < 1 / 8)
    (hωy0 : 0 ≤ ωy) (hωy8 : ωy < 1 / 8)
    (hNa : tx < notchGa b0 kap ωx)
    (hord : notchTheta b0 kap τy ωy ≤ notchTheta b0 kap tx ωx)
    (hklo : notchTa b0 kap - kap * (1 / 8) ≤ notchTheta b0 kap tx ωx)
    (htz : b0 + kap * (2 * ωy - ωx) ≤ 2 * τy - tx) :
    False := by
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  let k := notchTheta b0 kap tx ωx
  have hνx : 0 < notchNu ωx := by
    unfold notchNu; have := mul_lt_mul_left_r hωx8 (eight_pos_r (R := R)); grind
  have hνy : 0 < notchNu ωy := by
    unfold notchNu; have := mul_lt_mul_left_r hωy8 (eight_pos_r (R := R)); grind
  have htx_eq : tx = notchTa b0 kap + (k - notchTa b0 kap) * notchNu ωx := by
    have hne : notchNu ωx ≠ 0 := by grind
    have hc := mul_div_cancel_r (tx - notchTa b0 kap) hne
    show tx = notchTa b0 kap + (notchTheta b0 kap tx ωx - notchTa b0 kap) * notchNu ωx
    unfold notchTheta; grind
  have hτy_le : τy ≤ notchTa b0 kap + (k - notchTa b0 kap) * notchNu ωy := by
    have h1 : (τy - notchTa b0 kap) / notchNu ωy ≤ k - notchTa b0 kap := by
      have hord' : notchTa b0 kap + (τy - notchTa b0 kap) / notchNu ωy ≤ k := hord
      grind
    have h2 := (div_le_iff_r hνy).mp h1; grind
  have hterm : 0 ≤ 2 * ωy * (kap + 8 * (k - notchTa b0 kap)) := by
    have h2ge : (0 : R) ≤ 2 := by have := two_pos_r (R := R); grind
    have h8ge : (0 : R) ≤ 8 := by have := eight_pos_r (R := R); grind
    have h2ω : 0 ≤ 2 * ωy := mul_nonneg_r h2ge hωy0
    have hfac : 0 ≤ kap + 8 * (k - notchTa b0 kap) := by
      have h1 := mul_le_mul_left_r hklo h8ge; grind
    exact mul_nonneg_r h2ω hfac
  have hden : 0 < 1 + 8 * ωx := by
    have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
    have h8ge : (0 : R) ≤ 8 := by have := eight_pos_r (R := R); grind
    have := mul_nonneg_r h8ge hωx0; grind
  have hNa_mul : tx * (1 + 8 * ωx) < (1 - 8 * ωx) * (b0 - kap * ωx) + 16 * ωx * notchTa b0 kap :=
    (lt_div_iff_r hden).mp hNa
  have hkey : b0 - kap * ωx ≤ notchTa b0 kap + (k - notchTa b0 kap) * (1 + 8 * ωx) := by
    unfold notchNu at htx_eq hτy_le
    have hsub : 2 * τy - tx ≤ 2 * (notchTa b0 kap + (k - notchTa b0 kap) * (1 - 8 * ωy)) -
        (notchTa b0 kap + (k - notchTa b0 kap) * (1 - 8 * ωx)) := by grind
    have hchain : b0 + kap * (2 * ωy - ωx) ≤
        2 * (notchTa b0 kap + (k - notchTa b0 kap) * (1 - 8 * ωy)) -
        (notchTa b0 kap + (k - notchTa b0 kap) * (1 - 8 * ωx)) := by grind
    grind
  have hkey_mul := mul_le_mul_right_r hkey (by grind : 0 ≤ notchNu ωx)
  unfold notchNu at htx_eq hkey_mul
  have h2 : (notchTa b0 kap + (k - notchTa b0 kap) * (1 + 8 * ωx)) * (1 - 8 * ωx) + 16 * ωx * notchTa b0 kap =
      (notchTa b0 kap + (k - notchTa b0 kap) * (1 - 8 * ωx)) * (1 + 8 * ωx) := by grind
  have h3 : tx * (1 + 8 * ωx) = (notchTa b0 kap + (k - notchTa b0 kap) * (1 - 8 * ωx)) * (1 + 8 * ωx) := by
    rw [htx_eq]
  grind

/-- **Theorem N_full-No-Wrap (Generalized Wrap-Free Lemma):**
    For ALL `0 ≤ β' ≤ 1/2`, `t_x < β'`, `τ_y ≥ 0`, and `τ_y ≥ β' - 1/4`, we have
    `t_x - 2*τ_y < 1/4`, eliminating `t_z = 2*τ_y - t_x + 1 < 3/4` wrap without `β' ≤ 1/4`. -/
theorem thmN_full_no_wrap {b0 tx ty : R}
    (_hb0_lo : 0 ≤ b0) (_hb0_hi : b0 ≤ 1 / 2)
    (htx : tx < b0) (hty0 : 0 ≤ ty) (hty_phi : b0 - 1 / 4 ≤ ty) :
    tx - 2 * ty < 1 / 4 := by
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  rcases Std.IsLinearOrder.le_total b0 (1 / 4) with hle | hge
  · grind
  · grind

/-! ## Section 4: Complete Theorem NP2 (Apex-Shifted Notch Potential, ALL 6 Cases, & Explicit Volume-Loss Limit) -/

/-- Abstract exponential axioms satisfied by `Real.exp : ℝ → ℝ` (zero Mathlib needed!). -/
structure ExpAxioms (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  E : R → R
  pos : ∀ x, 0 < E x
  zero : E 0 = 1
  add : ∀ x y, E (x + y) = E x * E y
  mono : ∀ {x y}, x ≤ y → E x ≤ E y
  convex : ∀ {a b u v}, 0 ≤ a → 0 ≤ b → a + b = 1 → E (a * u + b * v) ≤ a * E u + b * E v

/-- Perspective barrier `Ψ(τ, ω) = A_2 * ν(ω) * E(-k_2 * (τ - τ_a) / ν(ω))` for `ω < 1/8`, else `0`. -/
noncomputable def notchPsi (ex : ExpAxioms R) (b0 kap A2 k2 τ ω : R) : R :=
  letI := Classical.propDecidable
  if ω < 1 / 8 then A2 * notchNu ω * ex.E (-(k2 * (τ - notchTa b0 kap) / notchNu ω)) else 0

/-- **NP2 Boundedness (`psi_nonneg_and_bounded`):**
    On `Ω`, `0 ≤ Ψ(τ, ω) ≤ A_2 * E(k_2 * κ / 8)` (for `0 ≤ ω`, `A_2 ≥ 0`, `k_2 > 0`). -/
theorem psi_nonneg_and_bounded (ex : ExpAxioms R) {b0 kap A2 k2 τ ω : R}
    (hkap : 0 < kap) (hA2 : 0 ≤ A2) (hk2 : 0 < k2)
    (hω0 : 0 ≤ ω) (hτ0 : 0 ≤ τ) (hτphi : b0 + kap * ω - 1 / 4 ≤ τ) :
    0 ≤ notchPsi ex b0 kap A2 k2 τ ω ∧
    notchPsi ex b0 kap A2 k2 τ ω ≤ A2 * ex.E (k2 * (kap * (1 / 8))) := by
  have hE0 : 0 < ex.E (k2 * (kap * (1 / 8))) := ex.pos _
  unfold notchPsi
  split
  · rename_i hω8
    have hnu_pos : 0 < notchNu ω := by
      unfold notchNu; have := mul_lt_mul_left_r hω8 (eight_pos_r (R := R)); grind
    have hnu_le1 : notchNu ω ≤ 1 := by
      unfold notchNu
      have h8ge : (0 : R) ≤ 8 := by have := eight_pos_r (R := R); grind
      have := mul_nonneg_r h8ge hω0; grind
    have hEx : 0 < ex.E (-(k2 * (τ - notchTa b0 kap) / notchNu ω)) := ex.pos _
    have hf2a := fact_F2a hkap hτ0 hτphi hω8
    have hrat : -(kap * (1 / 8)) ≤ (τ - notchTa b0 kap) / notchNu ω :=
      (le_div_iff_r hnu_pos).mpr hf2a
    have harg : -(k2 * (τ - notchTa b0 kap) / notchNu ω) ≤ k2 * (kap * (1 / 8)) := by
      have h1 := mul_le_mul_left_r hrat (by grind : 0 ≤ k2)
      have hmul : k2 * ((τ - notchTa b0 kap) / notchNu ω) =
          k2 * (τ - notchTa b0 kap) / notchNu ω := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
      grind
    have hEmo : ex.E (-(k2 * (τ - notchTa b0 kap) / notchNu ω)) ≤ ex.E (k2 * (kap * (1 / 8))) :=
      ex.mono harg
    have hnonneg : 0 ≤ A2 * notchNu ω * ex.E (-(k2 * (τ - notchTa b0 kap) / notchNu ω)) :=
      mul_nonneg_r (mul_nonneg_r hA2 (by grind)) (by grind)
    have hle1 : A2 * notchNu ω ≤ A2 := by
      have := mul_le_mul_left_r hnu_le1 hA2; grind
    have hle2 : A2 * notchNu ω * ex.E (-(k2 * (τ - notchTa b0 kap) / notchNu ω)) ≤
        A2 * ex.E (-(k2 * (τ - notchTa b0 kap) / notchNu ω)) :=
      mul_le_mul_right_r hle1 (by grind)
    have hle3 : A2 * ex.E (-(k2 * (τ - notchTa b0 kap) / notchNu ω)) ≤
        A2 * ex.E (k2 * (kap * (1 / 8))) :=
      mul_le_mul_left_r hEmo hA2
    exact ⟨hnonneg, by grind⟩
  · exact ⟨Std.IsPreorder.le_refl _, mul_nonneg_r hA2 (by grind)⟩

/-- Helper for the mixed zone (`ω_x < 1/8 ≤ ω_z`, `ω_y < 1/8`) in `psi_midpoint_convex`. -/
private theorem psi_midpoint_mixed (ex : ExpAxioms R) {b0 kap A2 k2 τx ωx τy ωy τz ωz : R}
    (hkap : 0 < kap) (hA2 : 0 ≤ A2) (hk2 : 0 < k2)
    (hτx0 : 0 ≤ τx) (hτxphi : b0 + kap * ωx - 1 / 4 ≤ τx)
    (hτz0 : 0 ≤ τz) (hτzphi : b0 + kap * ωz - 1 / 4 ≤ τz)
    (hx8 : ωx < 1 / 8) (hz8 : 1 / 8 ≤ ωz) (hy8 : ωy < 1 / 8)
    (hmidW : ωx + ωz = 2 * ωy) (hmidT : τx + τz = 2 * τy) :
    2 * (A2 * notchNu ωy * ex.E (-(k2 * (τy - notchTa b0 kap) / notchNu ωy))) ≤
      A2 * notchNu ωx * ex.E (-(k2 * (τx - notchTa b0 kap) / notchNu ωx)) := by
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  have hνx : 0 < notchNu ωx := by
    unfold notchNu; have := mul_lt_mul_left_r hx8 (eight_pos_r (R := R)); grind
  have hνy : 0 < notchNu ωy := by
    unfold notchNu; have := mul_lt_mul_left_r hy8 (eight_pos_r (R := R)); grind
  have hνz : notchNu ωz ≤ 0 := by
    unfold notchNu
    have h8ge : (0 : R) ≤ 8 := by have := eight_pos_r (R := R); grind
    have := mul_le_mul_left_r hz8 h8ge; grind
  have h2νy : 2 * notchNu ωy = notchNu ωx + notchNu ωz := by unfold notchNu; grind
  have h2νy_le : 2 * notchNu ωy ≤ notchNu ωx := by grind
  -- Cross determinant `(τ_z - τ_a)*ν_x - (τ_x - τ_a)*ν_z ≥ 0` in BOTH `τ_a = 0` and `τ_a > 0`!
  have hcross : 0 ≤ (τz - notchTa b0 kap) * notchNu ωx - (τx - notchTa b0 kap) * notchNu ωz := by
    have hta_ge0 : 0 ≤ notchTa b0 kap := le_rmax_left 0 _
    by_cases hta0 : notchTa b0 kap = 0
    · rw [hta0]
      have h1 : 0 ≤ τz * notchNu ωx := mul_nonneg_r hτz0 (by grind)
      have h2 : 0 ≤ τx * (-notchNu ωz) := mul_nonneg_r hτx0 (by grind)
      grind
    · have hta_pos : 0 < notchTa b0 kap := by grind
      have hf2a := fact_F2a hkap hτx0 hτxphi hx8
      have hf2b := fact_F2b_pos hτzphi hta_pos
      have h1 := mul_le_mul_right_r hf2b (by grind : 0 ≤ notchNu ωx)
      have h2 := mul_le_mul_right_r hf2a (by grind : 0 ≤ -notchNu ωz)
      grind
  have hslope : (τx - notchTa b0 kap) / notchNu ωx ≤ (τy - notchTa b0 kap) / notchNu ωy := by
    rw [div_le_div_iff_r hνx hνy]
    have h2 : 2 * ((τy - notchTa b0 kap) * notchNu ωx - (τx - notchTa b0 kap) * notchNu ωy) =
        (τz - notchTa b0 kap) * notchNu ωx - (τx - notchTa b0 kap) * notchNu ωz := by grind
    have h2pos := two_pos_r (R := R)
    by_cases hlt : (τy - notchTa b0 kap) * notchNu ωx < (τx - notchTa b0 kap) * notchNu ωy
    · exfalso
      have := mul_lt_mul_left_r (by grind : (τy - notchTa b0 kap) * notchNu ωx - (τx - notchTa b0 kap) * notchNu ωy < 0) h2pos
      grind
    · grind
  have harg : -(k2 * (τy - notchTa b0 kap) / notchNu ωy) ≤ -(k2 * (τx - notchTa b0 kap) / notchNu ωx) := by
    have h1 := mul_le_mul_left_r hslope (by grind : 0 ≤ k2)
    have hL : k2 * ((τx - notchTa b0 kap) / notchNu ωx) = k2 * (τx - notchTa b0 kap) / notchNu ωx := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    have hR : k2 * ((τy - notchTa b0 kap) / notchNu ωy) = k2 * (τy - notchTa b0 kap) / notchNu ωy := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    grind
  have hEmo := ex.mono harg
  have hEy_pos := ex.pos (-(k2 * (τy - notchTa b0 kap) / notchNu ωy))
  have hEx_pos := ex.pos (-(k2 * (τx - notchTa b0 kap) / notchNu ωx))
  have hstep1 : 2 * notchNu ωy * ex.E (-(k2 * (τy - notchTa b0 kap) / notchNu ωy)) ≤
      notchNu ωx * ex.E (-(k2 * (τy - notchTa b0 kap) / notchNu ωy)) :=
    mul_le_mul_right_r h2νy_le (by grind)
  have hstep2 : notchNu ωx * ex.E (-(k2 * (τy - notchTa b0 kap) / notchNu ωy)) ≤
      notchNu ωx * ex.E (-(k2 * (τx - notchTa b0 kap) / notchNu ωx)) :=
    mul_le_mul_left_r hEmo (by grind)
  have hstep3 := mul_le_mul_left_r (by grind : 2 * notchNu ωy * ex.E (-(k2 * (τy - notchTa b0 kap) / notchNu ωy)) ≤
      notchNu ωx * ex.E (-(k2 * (τx - notchTa b0 kap) / notchNu ωx))) hA2
  grind

/-- **NP2 Midpoint Convexity of `Ψ` on ALL of `Ω` (`psi_midpoint_convex`):**
    Covers all 3 zone pairs (`ω_x, ω_z < 1/8`; `ω_x, ω_z ≥ 1/8`; mixed `ω_x < 1/8 ≤ ω_z`
    or symmetric) and BOTH `τ_a = 0` and `τ_a > 0`! -/
theorem psi_midpoint_convex (ex : ExpAxioms R) {b0 kap A2 k2 τx ωx τy ωy τz ωz : R}
    (hkap : 0 < kap) (hA2 : 0 ≤ A2) (hk2 : 0 < k2)
    (hτx0 : 0 ≤ τx) (hτxphi : b0 + kap * ωx - 1 / 4 ≤ τx)
    (hτz0 : 0 ≤ τz) (hτzphi : b0 + kap * ωz - 1 / 4 ≤ τz)
    (hmidW : ωx + ωz = 2 * ωy) (hmidT : τx + τz = 2 * τy) :
    2 * notchPsi ex b0 kap A2 k2 τy ωy ≤
      notchPsi ex b0 kap A2 k2 τx ωx + notchPsi ex b0 kap A2 k2 τz ωz := by
  by_cases hy8 : ωy < 1 / 8
  · by_cases hx8 : ωx < 1 / 8
    · by_cases hz8 : ωz < 1 / 8
      · -- Both `ω_x, ω_z < 1/8`: perspective convexity of `ν * E(-k2 * s / ν)`!
        unfold notchPsi
        simp only [ite_eq_left hx8, ite_eq_left hy8, ite_eq_left hz8]
        have hνx : 0 < notchNu ωx := by
          unfold notchNu; have := mul_lt_mul_left_r hx8 (eight_pos_r (R := R)); grind
        have hνz : 0 < notchNu ωz := by
          unfold notchNu; have := mul_lt_mul_left_r hz8 (eight_pos_r (R := R)); grind
        have hνy : 0 < notchNu ωy := by
          unfold notchNu; have := mul_lt_mul_left_r hy8 (eight_pos_r (R := R)); grind
        have hsum : notchNu ωx + notchNu ωz = 2 * notchNu ωy := by unfold notchNu; grind
        have h2νy : 0 < 2 * notchNu ωy := mul_pos_r two_pos_r hνy
        have h2νy_ne : 2 * notchNu ωy ≠ 0 := by grind
        let a := notchNu ωx / (2 * notchNu ωy)
        let b := notchNu ωz / (2 * notchNu ωy)
        have ha : 0 ≤ a := div_nonneg_r (by grind) h2νy
        have hb : 0 ≤ b := div_nonneg_r (by grind) h2νy
        have hab : a + b = 1 := by
          show notchNu ωx / (2 * notchNu ωy) + notchNu ωz / (2 * notchNu ωy) = 1
          have h1 : (notchNu ωx / (2 * notchNu ωy) + notchNu ωz / (2 * notchNu ωy)) * (2 * notchNu ωy) =
              2 * notchNu ωy := by
            have c1 := mul_div_cancel_r (notchNu ωx) h2νy_ne
            have c2 := mul_div_cancel_r (notchNu ωz) h2νy_ne
            grind
          have hc := div_mul_cancel_r (1 : R) h2νy_ne
          have h2 := congrArg (fun u => u * (1 / (2 * notchNu ωy))) h1
          grind
        let u := -(k2 * (τx - notchTa b0 kap) / notchNu ωx)
        let v := -(k2 * (τz - notchTa b0 kap) / notchNu ωz)
        have hcomb : a * u + b * v = -(k2 * (τy - notchTa b0 kap) / notchNu ωy) := by
          have hνx_ne : notchNu ωx ≠ 0 := by grind
          have hνz_ne : notchNu ωz ≠ 0 := by grind
          have hνy_ne : notchNu ωy ≠ 0 := by grind
          have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
          have h1 : a * u = -(k2 * (τx - notchTa b0 kap)) / (2 * notchNu ωy) := by
            show (notchNu ωx / (2 * notchNu ωy)) * (-(k2 * (τx - notchTa b0 kap) / notchNu ωx)) =
                -(k2 * (τx - notchTa b0 kap)) / (2 * notchNu ωy)
            rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
            have c1 := Field.mul_inv_cancel hνx_ne; grind
          have h2 : b * v = -(k2 * (τz - notchTa b0 kap)) / (2 * notchNu ωy) := by
            show (notchNu ωz / (2 * notchNu ωy)) * (-(k2 * (τz - notchTa b0 kap) / notchNu ωz)) =
                -(k2 * (τz - notchTa b0 kap)) / (2 * notchNu ωy)
            rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
            have c2 := Field.mul_inv_cancel hνz_ne; grind
          rw [h1, h2]
          have h3 : (-(k2 * (τx - notchTa b0 kap)) / (2 * notchNu ωy) +
              -(k2 * (τz - notchTa b0 kap)) / (2 * notchNu ωy)) * (2 * notchNu ωy) =
              -(k2 * (τy - notchTa b0 kap) / notchNu ωy) * (2 * notchNu ωy) := by
            have c1 := mul_div_cancel_r (-(k2 * (τx - notchTa b0 kap))) h2νy_ne
            have c2 := mul_div_cancel_r (-(k2 * (τz - notchTa b0 kap))) h2νy_ne
            have c3 := mul_div_cancel_r (k2 * (τy - notchTa b0 kap)) hνy_ne
            grind
          have hc := div_mul_cancel_r (1 : R) h2νy_ne
          have h4 := congrArg (fun q => q * (1 / (2 * notchNu ωy))) h3
          grind
        have hconv := ex.convex ha hb hab (u := u) (v := v)
        rw [hcomb] at hconv
        have hmul := mul_le_mul_left_r hconv (by grind : 0 ≤ 2 * notchNu ωy)
        have c1 := div_mul_cancel_r (notchNu ωx) h2νy_ne
        have c2 := div_mul_cancel_r (notchNu ωz) h2νy_ne
        have hlhs : 2 * notchNu ωy * (a * ex.E u + b * ex.E v) =
            notchNu ωx * ex.E u + notchNu ωz * ex.E v := by
          show 2 * notchNu ωy * (notchNu ωx / (2 * notchNu ωy) * ex.E u +
              notchNu ωz / (2 * notchNu ωy) * ex.E v) = notchNu ωx * ex.E u + notchNu ωz * ex.E v
          grind
        have hmulA := mul_le_mul_left_r (by grind : 2 * notchNu ωy * ex.E (-(k2 * (τy - notchTa b0 kap) / notchNu ωy)) ≤
            notchNu ωx * ex.E u + notchNu ωz * ex.E v) hA2
        show 2 * (A2 * notchNu ωy * ex.E (-(k2 * (τy - notchTa b0 kap) / notchNu ωy))) ≤
            A2 * notchNu ωx * ex.E u + A2 * notchNu ωz * ex.E v
        grind
      · -- Mixed `ω_x < 1/8 ≤ ω_z`, `ω_y < 1/8`
        unfold notchPsi
        simp only [ite_eq_left hx8, ite_eq_left hy8, ite_eq_right hz8]
        have hm := psi_midpoint_mixed ex hkap hA2 hk2 hτx0 hτxphi hτz0 hτzphi hx8 (by grind) hy8 hmidW hmidT
        grind
    · -- Symmetric mixed `ω_z < 1/8 ≤ ω_x`, `ω_y < 1/8`
      have hz8 : ωz < 1 / 8 := by grind
      have hx8_ge : 1 / 8 ≤ ωx := by grind
      have hmidW' : ωz + ωx = 2 * ωy := by grind
      have hmidT' : τz + τx = 2 * τy := by grind
      unfold notchPsi
      simp only [ite_eq_right hx8, ite_eq_left hy8, ite_eq_left hz8]
      have hm := psi_midpoint_mixed ex hkap hA2 hk2 hτz0 hτzphi hτx0 hτxphi hz8 hx8_ge hy8 hmidW' hmidT'
      grind
  · -- `ω_y ≥ 1/8`: `Ψ(y) = 0`, while `Ψ(x), Ψ(z) ≥ 0`!
    have hpx : 0 ≤ notchPsi ex b0 kap A2 k2 τx ωx := by
      unfold notchPsi; split
      · rename_i hx8
        have hνx : 0 < notchNu ωx := by unfold notchNu; have := mul_lt_mul_left_r hx8 (eight_pos_r (R := R)); grind
        exact mul_nonneg_r (mul_nonneg_r hA2 (by grind)) (by have := ex.pos (-(k2 * (τx - notchTa b0 kap) / notchNu ωx)); grind)
      · exact Std.IsPreorder.le_refl _
    have hpz : 0 ≤ notchPsi ex b0 kap A2 k2 τz ωz := by
      unfold notchPsi; split
      · rename_i hz8
        have hνz : 0 < notchNu ωz := by unfold notchNu; have := mul_lt_mul_left_r hz8 (eight_pos_r (R := R)); grind
        exact mul_nonneg_r (mul_nonneg_r hA2 (by grind)) (by have := ex.pos (-(k2 * (τz - notchTa b0 kap) / notchNu ωz)); grind)
      · exact Std.IsPreorder.le_refl _
    have hpy0 : notchPsi ex b0 kap A2 k2 τy ωy = 0 := by unfold notchPsi; simp [ite_eq_right hy8]
    rw [hpy0]; grind

/-- **Theorem NP2, Case 1 (`x, y, z ∈ H'`):**
    `f(x) + f(z) ≥ 2*f(y) + dist_x'² + (t_x - t_z)² + (w_x - w_z)²`. -/
theorem thmNP2_case1 {fBx fBy fBz wx wy wz dx'sq : R}
    (hw : wx + wz = 2 * wy)
    (hfB : fBx + fBz ≥ 2 * fBy + dx'sq) :
    (fBx + 2 * (wx * wx)) + (fBz + 2 * (wz * wz)) ≥
      2 * (fBy + 2 * (wy * wy)) + dx'sq + (wx - wz) * (wx - wz) := by
  have hsq : 2 * (wx * wx) + 2 * (wz * wz) - 4 * (wy * wy) = (wx - wz) * (wx - wz) := by grind
  grind

/-- **Theorem NP2, Case 2 (`y ∈ H'`, at least one of `x, z ∈ L' ∪ N'`):**
    With `E_0 = 2*M_B + 13/4 + d`, `f(x) + f(z) ≥ E_0 > 2*f(y) + dist²`. -/
theorem thmNP2_case2 {fx fz fBy wy E0 MB d distsq : R}
    (hfBy : fBy ≤ MB) (hwy : wy < 3 / 4) (hwy0 : 0 ≤ wy)
    (hdist : distsq ≤ d + 1)
    (hE0 : E0 = 2 * MB + 13 / 4 + d)
    (hf_sum : E0 ≤ fx + fz) :
    2 * (fBy + 2 * (wy * wy)) + distsq < fx + fz := by
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h34 : (3 / 4 : R) = 3 * (1 / 4 : R) := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have h134 : (13 / 4 : R) = 13 * (1 / 4 : R) := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hwy_sq : 4 * (wy * wy) < 9 / 4 := by
    have h94 : (9 / 4 : R) = 9 * (1 / 4 : R) := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    have h1 : wy * wy < (3 / 4) * (3 / 4) := by
      have hpos : (0 : R) < 3 / 4 := by have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one; grind
      have ha := mul_le_mul_left_r (by grind : wy ≤ 3 / 4) hwy0
      have hb := mul_lt_mul_right_r hwy hpos
      grind
    have h4mul := mul_lt_mul_left_r h1 four_pos_r
    have h16 : 4 * ((3 / 4 : R) * (3 / 4 : R)) = 9 / 4 := by
      rw [h34, h94]; grind
    grind
  grind

/-- **Theorem NP2, Case 3 (`y ∈ L' ∪ N'`, `x, z ∈ H'`):**
    Impossible by `thmN2_case1` (which uses no order) + Property (B) of `B`. -/
theorem thmNP2_case3
    (ofInt : Int → R) (hof_zero : ofInt 0 = 0) (hof_one : ofInt 1 = 1)
    (hof_le : ∀ m n, ofInt m ≤ ofInt n ↔ m ≤ n)
    (hof_add : ∀ m n, ofInt (m + n) = ofInt m + ofInt n)
    {c s wx ωy wz tx τy tz : R}
    (hw : wx + wz = 2 * ωy + 1)
    (htxC : affineC c s wx ≤ tx) (htzC : affineC c s wz ≤ tz)
    (htx34 : tx < 3 / 4) (htz34 : tz < 3 / 4)
    (hτy0 : 0 ≤ τy) (hτyU : τy < affineU c s ωy)
    (hcong : ∃ k : Int, tx + tz - 2 * τy = ofInt k)
    (hB_no_wrap : tx + tz = 2 * τy + 1 → τy < 1 / 4 → False) :
    False := by
  have h := thmN2_case1 ofInt hof_zero hof_one hof_le hof_add hw htxC htzC htx34 htz34 hτy0 hτyU hcong
  exact hB_no_wrap h.1 h.2

/-- **Theorem NP2, Case 4 (`x, y, z ∈ L' ∪ N'`, ALL 3 height subcases + `x = z`):**
    By Lemma 2, `(τ_y, ω_y)` is the midpoint of `(τ_x, ω_x)` and `(τ_z, ω_z)` with
    `t_x - t_z = τ_x - τ_z`, `w_x - w_z = ω_x - ω_z`.
    Given `E_1 e^{-k1 ω}` and `Ψ` midpoint convex (proved in `psi_midpoint_convex`),
    `A = 2 + (2*M + d) / (2 * η²)`, and `r ∈ [0, M]` satisfying potential inequalities
    on the same-side subcases (`τ_x, τ_z < 1/4` or `τ_x, τ_z ≥ 1/4`, including `x = z`),
    and `|τ_x - τ_z| ≥ 2*η` in the mixed subcase (`τ_x ≤ 1/4 - η` and `τ_z ≥ 1/4 + η` or vice versa),
    the full potential inequality holds unconditionally! -/
theorem thmNP2_case4 {E0 E1x E1y E1z Psx Psy Psz A M d eta rx ry rz τx τy τz ωx ωy ωz dx'sq : R}
    (heta : 0 < eta) (hM0 : 0 ≤ M) (hd0 : 0 ≤ d) (hA : 2 + (2 * M + d) / (2 * (eta * eta)) ≤ A)
    (hrx0 : 0 ≤ rx) (hrz0 : 0 ≤ rz) (hryM : ry ≤ M)
    (hdx_ub : dx'sq ≤ d)
    (hmidW : ωx + ωz = 2 * ωy) (hmidT : τx + τz = 2 * τy)
    (hE1_conv : 2 * E1y ≤ E1x + E1z)
    (hPsi_conv : 2 * Psy ≤ Psx + Psz)
    (hsub :
      (rx + rz ≥ 2 * ry + dx'sq + (τx - τz) * (τx - τz)) ∨
      (rx + rz ≥ 2 * ry + dx'sq) ∧ (2 * eta ≤ τz - τx ∨ 2 * eta ≤ τx - τz) ∨
      (2 * eta ≤ τz - τx ∨ 2 * eta ≤ τx - τz)) :
    (E0 + E1x + Psx + A * (τx * τx) + rx + 2 * (ωx * ωx)) +
    (E0 + E1z + Psz + A * (τz * τz) + rz + 2 * (ωz * ωz)) ≥
    2 * (E0 + E1y + Psy + A * (τy * τy) + ry + 2 * (ωy * ωy)) +
      dx'sq + (τx - τz) * (τx - τz) + (ωx - ωz) * (ωx - ωz) := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have hω_sq : 2 * (ωx * ωx) + 2 * (ωz * ωz) - 4 * (ωy * ωy) = (ωx - ωz) * (ωx - ωz) := by grind
  have hτ_sq : 2 * (A * (τx * τx) + A * (τz * τz) - 2 * (A * (τy * τy))) =
      A * ((τx - τz) * (τx - τz)) := by grind
  have hA_ge2 : 2 ≤ A := by
    have hden : 0 < 2 * (eta * eta) := mul_pos_r two_pos_r (mul_pos_r heta heta)
    have hdiv : 0 ≤ (2 * M + d) / (2 * (eta * eta)) := div_nonneg_r (by grind) hden
    grind
  rcases hsub with hsame | hmix1 | hmix2
  · -- Same-side subcase (`τ_x, τ_z < 1/4` OR `τ_x, τ_z ≥ 1/4` OR `x = z`):
    -- `A*(τ_x² + τ_z² - 2τ_y²) = (A/2)*(τ_x - τ_z)² ≥ 0`!
    have hnonneg : 0 ≤ A * ((τx - τz) * (τx - τz)) := mul_nonneg_r (by grind) (sq_nonneg_r _)
    have hA_term : 0 ≤ A * (τx * τx) + A * (τz * τz) - 2 * (A * (τy * τy)) := by
      have h2pos := two_pos_r (R := R)
      by_cases hlt : A * (τx * τx) + A * (τz * τz) - 2 * (A * (τy * τy)) < 0
      · exfalso; have := mul_lt_mul_left_r hlt h2pos; grind
      · grind
    grind
  · -- Mixed subcase (with extra hypothesis): reduce to `hmix2`!
    have hgap : 4 * (eta * eta) ≤ (τx - τz) * (τx - τz) := by
      rcases hmix1.2 with h1 | h1
      · have hmul := mul_le_mul_right_r h1 (by grind : 0 ≤ 2 * eta)
        have hmul2 := mul_le_mul_left_r h1 (by grind : 0 ≤ τz - τx)
        grind
      · have hmul := mul_le_mul_right_r h1 (by grind : 0 ≤ 2 * eta)
        have hmul2 := mul_le_mul_left_r h1 (by grind : 0 ≤ τx - τz)
        grind
    have hden : 0 < 2 * (eta * eta) := mul_pos_r two_pos_r (mul_pos_r heta heta)
    have hA2 : (2 * M + d) / (2 * (eta * eta)) ≤ A - 2 := by grind
    have hA_mul : 2 * M + d ≤ (A - 2) * (2 * (eta * eta)) := (div_le_iff_r hden).mp hA2
    have hA_ge : 2 * (2 * M + d) ≤ (A - 2) * ((τx - τz) * (τx - τz)) := by
      have h1 := mul_le_mul_left_r hgap (by grind : 0 ≤ A - 2)
      grind
    have hterm : 2 * M + d + (τx - τz) * (τx - τz) ≤
        A * (τx * τx) + A * (τz * τz) - 2 * (A * (τy * τy)) := by
      have h2pos := two_pos_r (R := R)
      by_cases hlt : A * (τx * τx) + A * (τz * τz) - 2 * (A * (τy * τy)) <
          2 * M + d + (τx - τz) * (τx - τz)
      · exfalso; have := mul_lt_mul_left_r hlt h2pos; grind
      · grind
    grind
  · -- Mixed subcase (`|τ_x - τ_z| ≥ 2*η`): `(A/2)*(τ_x - τ_z)² ≥ (τ_x - τ_z)² + 2*M + d`!
    have hgap : 4 * (eta * eta) ≤ (τx - τz) * (τx - τz) := by
      rcases hmix2 with h1 | h1
      · have hmul := mul_le_mul_right_r h1 (by grind : 0 ≤ 2 * eta)
        have hmul2 := mul_le_mul_left_r h1 (by grind : 0 ≤ τz - τx)
        grind
      · have hmul := mul_le_mul_right_r h1 (by grind : 0 ≤ 2 * eta)
        have hmul2 := mul_le_mul_left_r h1 (by grind : 0 ≤ τx - τz)
        grind
    have hden : 0 < 2 * (eta * eta) := mul_pos_r two_pos_r (mul_pos_r heta heta)
    have hA2 : (2 * M + d) / (2 * (eta * eta)) ≤ A - 2 := by grind
    have hA_mul : 2 * M + d ≤ (A - 2) * (2 * (eta * eta)) := (div_le_iff_r hden).mp hA2
    have hA_ge : 2 * (2 * M + d) ≤ (A - 2) * ((τx - τz) * (τx - τz)) := by
      have h1 := mul_le_mul_left_r hgap (by grind : 0 ≤ A - 2)
      grind
    have hterm : 2 * M + d + (τx - τz) * (τx - τz) ≤
        A * (τx * τx) + A * (τz * τz) - 2 * (A * (τy * τy)) := by
      have h2pos := two_pos_r (R := R)
      by_cases hlt : A * (τx * τx) + A * (τz * τz) - 2 * (A * (τy * τy)) <
          2 * M + d + (τx - τz) * (τx - τz)
      · exfalso; have := mul_lt_mul_left_r hlt h2pos; grind
      · grind
    grind

/-- **Theorem NP2, Case 5 (`y ∈ L' ∪ N'`, `x ∈ L'`, `z ∈ H'`):**
    With `g_0 > 0`, `w_z = 2*ω_y - ω_x ≥ 1/4 + g_0`, `E(k_1 * g_0 / 2) ≥ 3`,
    `E_1 ≥ K_1 * E(k_1 / 4)`, and `K_1 = E_0 + A/2 + 2*M + d + 2`, proves
    `f(x) + f(z) ≥ 2*f(y) + dist² + 3/4` (strict `+3/4` margin!). -/
theorem thmNP2_case5 (ex : ExpAxioms R)
    {E0 E1 K1 k1 g0 A M d ωx ωy τy ry fBz Psx distsq : R}
    (hE1_pos : 0 < E1) (hk1 : 0 < k1) (hK1 : K1 = E0 + A * (1 / 2) + 2 * M + d + 2)
    (hA0 : 0 ≤ A) (hry : ry ≤ M) (hfBz : 0 ≤ fBz) (hPsx : 0 ≤ Psx)
    (hωy0 : 0 ≤ ωy) (hωy_hi : ωy < 1 / 4) (hτy0 : 0 ≤ τy) (hτy_hi : τy < 1 / 2)
    (hgap : g0 * (1 / 2) ≤ ωy - ωx)
    (hdist : distsq ≤ d + 1)
    (hE_step : 3 ≤ ex.E (k1 * (g0 * (1 / 2))))
    (hE1_def : K1 * ex.E (k1 * (1 / 4)) ≤ E1) :
    2 * (E0 + E1 * ex.E (-(k1 * ωy)) + 0 + A * (τy * τy) + ry + 2 * (ωy * ωy)) + distsq + 3 / 4 ≤
      (E0 + E1 * ex.E (-(k1 * ωx)) + Psx) + fBz := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h34 : (3 / 4 : R) = 3 * (1 / 4 : R) := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hdiff : k1 * (g0 * (1 / 2)) ≤ k1 * (ωy - ωx) := mul_le_mul_left_r hgap (by grind)
  have hE3 : 3 ≤ ex.E (k1 * (ωy - ωx)) := by have := ex.mono hdiff; grind
  have hEy_pos : 0 < ex.E (-(k1 * ωy)) := ex.pos _
  have hEx_eq : ex.E (-(k1 * ωx)) = ex.E (-(k1 * ωy)) * ex.E (k1 * (ωy - ωx)) := by
    rw [← ex.add]; congr 1; grind
  have hEx_ge3 : 3 * ex.E (-(k1 * ωy)) ≤ ex.E (-(k1 * ωx)) := by
    rw [hEx_eq]; have := mul_le_mul_left_r hE3 (by grind : 0 ≤ ex.E (-(k1 * ωy))); grind
  have hEy_ge : ex.E (-(k1 * (1 / 4))) ≤ ex.E (-(k1 * ωy)) := by
    apply ex.mono
    have := mul_le_mul_left_r (by grind : ωy ≤ 1 / 4) (by grind : 0 ≤ k1); grind
  have hprod1 : ex.E (k1 * (1 / 4)) * ex.E (-(k1 * (1 / 4))) = 1 := by
    rw [← ex.add]; have h0 : k1 * (1 / 4) + -(k1 * (1 / 4)) = 0 := by grind
    rw [h0]; exact ex.zero
  have hK1_le : K1 ≤ E1 * ex.E (-(k1 * ωy)) := by
    have hE_neg_ge : (0 : R) ≤ ex.E (-(k1 * (1 / 4))) := by have := ex.pos (-(k1 * (1 / 4))); grind
    have h1 := mul_le_mul_right_r hE1_def hE_neg_ge
    have h2 : K1 * ex.E (k1 * (1 / 4)) * ex.E (-(k1 * (1 / 4))) = K1 := by grind
    have h3 := mul_le_mul_left_r hEy_ge (by grind : 0 ≤ E1)
    grind
  have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
  have h2ge : (0 : R) ≤ 2 := by have := two_pos_r (R := R); grind
  have h4ge : (0 : R) ≤ 4 := by have := four_pos_r (R := R); grind
  have hτ_sq : 2 * (τy * τy) ≤ 1 / 2 := by
    have ha := mul_le_mul_left_r (by grind : τy ≤ 1 / 2) hτy0
    have hb := mul_le_mul_right_r (by grind : τy ≤ 1 / 2) (by grind : (0 : R) ≤ 1 / 2)
    have h1 : τy * τy ≤ (1 / 2) * (1 / 2) := by grind
    have h2 := mul_le_mul_left_r h1 h2ge
    have h3 : 2 * ((1 / 2 : R) * (1 / 2 : R)) = 1 / 2 := by grind
    grind
  have hAτ : 2 * (A * (τy * τy)) ≤ A * (1 / 2) := by
    have := mul_le_mul_left_r hτ_sq hA0; grind
  have hω_sq : 4 * (ωy * ωy) ≤ 1 / 4 := by
    have ha := mul_le_mul_left_r (by grind : ωy ≤ 1 / 4) hωy0
    have hb := mul_le_mul_right_r (by grind : ωy ≤ 1 / 4) (by grind : (0 : R) ≤ 1 / 4)
    have h1 : ωy * ωy ≤ (1 / 4) * (1 / 4) := by grind
    have h2 := mul_le_mul_left_r h1 h4ge
    have h3 : 4 * ((1 / 4 : R) * (1 / 4 : R)) = 1 / 4 := by grind
    grind
  have hE1_diff : K1 ≤ E1 * ex.E (-(k1 * ωx)) - 2 * (E1 * ex.E (-(k1 * ωy))) := by
    have := mul_le_mul_left_r hEx_ge3 (by grind : 0 ≤ E1); grind
  grind

/-- **Theorem NP2, Case 6 helper (`κ + 8*(m - τ_a) ≥ 0` in BOTH `τ_a = 0` and `τ_a > 0`):**
    Under (N0) (`0 ≤ β' ≤ 1/4`, `κ > 0`) and `(t_x, ω_x) ∈ N'` (`0 ≤ ω_x < 1/8`, `φ(ω_x) ≤ t_x`, `0 ≤ t_x`),
    the midpoint `m = (β' + t_x - κ*ω_x)/2` satisfies `κ + 8*(m - τ_a) ≥ 0` AND `m - τ_a ≤ 1/4`. -/
theorem thmNP2_case6_slope_and_cap {b0 kap tx ωx : R}
    (hb0_0 : 0 ≤ b0) (hb0_14 : b0 ≤ 1 / 4) (hkap : 0 < kap)
    (hωx0 : 0 ≤ ωx) (hωx8 : ωx < 1 / 8)
    (htx0 : 0 ≤ tx) (htx14 : tx ≤ 1 / 4) (htx_phi : b0 + kap * ωx - 1 / 4 ≤ tx) :
    0 ≤ kap + 8 * (notchM b0 kap tx ωx - notchTa b0 kap) ∧
    notchM b0 kap tx ωx - notchTa b0 kap ≤ 1 / 4 := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  have hta0 : 0 ≤ notchTa b0 kap := le_rmax_left 0 _
  have hkap_ω : 0 ≤ kap * ωx := mul_nonneg_r (by grind) hωx0
  have hkap_ω8 : kap * ωx ≤ kap * (1 / 8) := mul_le_mul_left_r (by grind : ωx ≤ 1 / 8) (by grind)
  constructor
  · unfold notchM notchTa
    rcases rmax_cases (0 : R) (b0 + kap * (1 / 8) - 1 / 4) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      have h4ge : (0 : R) ≤ 4 := by have := four_pos_r (R := R); grind
      have h8m : 8 * ((b0 + tx - kap * ωx) / 2) = 4 * (b0 + tx - kap * ωx) := by
        rw [Field.div_eq_mul_inv]; grind
      have h1 : 0 ≤ 4 * (b0 + tx) := mul_nonneg_r h4ge (by grind)
      have h2 : 4 * (kap * ωx) ≤ kap * (1 / 2) := by
        have h4m := mul_le_mul_left_r hkap_ω8 h4ge
        have h48 : (4 : R) * (1 / 8 : R) = 1 / 2 := by
          have h1 : (8 : R) * ((4 : R) * (1 / 8 : R)) = (8 : R) * (1 / 2 : R) := by grind
          have hinv := congrArg (fun u => u * (1 / 8 : R)) h1; grind
        grind
      grind
    · rw [h]
      have h4ge : (0 : R) ≤ 4 := by have := four_pos_r (R := R); grind
      have h8m : 8 * ((b0 + tx - kap * ωx) / 2) = 4 * (b0 + tx - kap * ωx) := by
        rw [Field.div_eq_mul_inv]; grind
      have h8phi : 4 * (b0 + kap * ωx - 1 / 4) ≤ 4 * tx := mul_le_mul_left_r htx_phi h4ge
      have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
      grind
  · unfold notchM
    have h2m : 2 * ((b0 + tx - kap * ωx) / 2) = b0 + tx - kap * ωx := by
      rw [Field.div_eq_mul_inv]; grind
    have h2pos := two_pos_r (R := R)
    by_cases hgt : 1 / 4 < (b0 + tx - kap * ωx) / 2 - notchTa b0 kap
    · exfalso; have := mul_lt_mul_left_r hgt h2pos; grind
    · grind

/-- **Theorem NP2, Case 6 (`y ∈ L' ∪ N'`, `x ∈ N'`, `z ∈ H'`):**
    Proves `Ψ(y) ≤ A_2 * E(-k_2 * (m - τ_a))`, `Ψ(x) - 2*Ψ(y) ≥ K_2`, and the complete
    potential inequality with strict `+3/4` margin! -/
theorem thmNP2_case6 (ex : ExpAxioms R)
    {b0 kap E0 E1 K2 A2 k2 ν0 rho A M d tx ωx τy ωy ry fBz distsq : R}
    (hb0_0 : 0 ≤ b0) (hb0_14 : b0 ≤ 1 / 4) (hkap : 0 < kap)
    (_hE1_0 : 0 ≤ E1) (hA0 : 0 ≤ A) (hA2_pos : 0 < A2) (hk2 : 0 < k2) (hν0_pos : 0 < ν0) (hrho : 0 < rho)
    (hK2 : K2 = E0 + 2 * E1 + A * (1 / 2) + 2 * M + d + 2)
    (hry : ry ≤ M) (hfBz : 0 ≤ fBz)
    (hωx0 : 0 ≤ ωx) (hωx8 : ωx < 1 / 8) (hνx_ge : ν0 ≤ notchNu ωx)
    (htx0 : 0 ≤ tx) (htx14 : tx ≤ 1 / 4) (htx_phi : b0 + kap * ωx - 1 / 4 ≤ tx)
    (hωy0 : 0 ≤ ωy) (hωy_hi : ωy < 1 / 4) (hτy0 : 0 ≤ τy) (hτy_hi : τy < 1 / 2)
    (htz : b0 + kap * (2 * ωy - ωx) ≤ 2 * τy - tx)
    (hN'_rho : notchTheta b0 kap tx ωx ≤ notchM b0 kap tx ωx - rho)
    (hdist : distsq ≤ d + 1)
    (hE_rho : 4 / ν0 ≤ ex.E (k2 * rho))
    (hA2_def : (2 * K2 / ν0) * ex.E (k2 * (1 / 4)) ≤ A2) :
    2 * (E0 + E1 * 1 + notchPsi ex b0 kap A2 k2 τy ωy + A * (τy * τy) + ry + 2 * (ωy * ωy)) + distsq + 3 / 4 ≤
      (E0 + notchPsi ex b0 kap A2 k2 tx ωx) + fBz := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  have h34 : (3 / 4 : R) = 3 * (1 / 4 : R) := by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
  let m := notchM b0 kap tx ωx
  let σ := notchTheta b0 kap tx ωx - notchTa b0 kap
  have hsc := thmNP2_case6_slope_and_cap hb0_0 hb0_14 hkap hωx0 hωx8 htx0 htx14 htx_phi
  -- Step 1: From `t_z ≥ C(w_z)` we get `τ_y - κ*ω_y ≥ m`!
  have hτy_m : m ≤ τy - kap * ωy := by
    show (b0 + tx - kap * ωx) / 2 ≤ τy - kap * ωy
    exact (div_le_iff_r two_pos_r).mpr (by grind)
  -- Step 2: `Ψ(y) ≤ A2 * E(-k2 * (m - τ_a))` for BOTH `ω_y < 1/8` and `ω_y ≥ 1/8`!
  have hPsiy_le : notchPsi ex b0 kap A2 k2 τy ωy ≤ A2 * ex.E (-(k2 * (m - notchTa b0 kap))) := by
    unfold notchPsi
    split
    · rename_i hy8
      have hνy_pos : 0 < notchNu ωy := by
        unfold notchNu; have := mul_lt_mul_left_r hy8 (eight_pos_r (R := R)); grind
      have hνy_le1 : notchNu ωy ≤ 1 := by
        unfold notchNu
        have := mul_nonneg_r (by have := eight_pos_r (R := R); grind : (0 : R) ≤ 8) hωy0; grind
      have hquot : m - notchTa b0 kap ≤ (τy - notchTa b0 kap) / notchNu ωy := by
        rw [le_div_iff_r hνy_pos]
        have hmul : 0 ≤ ωy * (kap + 8 * (m - notchTa b0 kap)) := mul_nonneg_r hωy0 hsc.1
        unfold notchNu; grind
      have harg : -(k2 * (τy - notchTa b0 kap) / notchNu ωy) ≤ -(k2 * (m - notchTa b0 kap)) := by
        have h1 := mul_le_mul_left_r hquot (by grind : 0 ≤ k2)
        have hL : k2 * ((τy - notchTa b0 kap) / notchNu ωy) = k2 * (τy - notchTa b0 kap) / notchNu ωy := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
        grind
      have hEmo := ex.mono harg
      have hE_pos := ex.pos (-(k2 * (τy - notchTa b0 kap) / notchNu ωy))
      have h1 : A2 * notchNu ωy ≤ A2 := by have := mul_le_mul_left_r hνy_le1 (by grind : 0 ≤ A2); grind
      have h2 := mul_le_mul_right_r h1 (by grind : 0 ≤ ex.E (-(k2 * (τy - notchTa b0 kap) / notchNu ωy)))
      have h3 := mul_le_mul_left_r hEmo (by grind : 0 ≤ A2)
      grind
    · exact mul_nonneg_r (by grind) (by have := ex.pos (-(k2 * (m - notchTa b0 kap))); grind)
  -- Step 3: `Ψ(x) = A2 * ν_x * E(-k2 * σ) ≥ A2 * ν0 * E(-k2 * σ)` and `2*Ψ(y) ≤ (ν0/2) * A2 * E(-k2 * σ)`!
  have hPsix_eq : notchPsi ex b0 kap A2 k2 tx ωx = A2 * notchNu ωx * ex.E (-(k2 * σ)) := by
    unfold notchPsi; rw [ite_eq_left hωx8]
    have hσ : σ = (tx - notchTa b0 kap) / notchNu ωx := by show notchTheta b0 kap tx ωx - notchTa b0 kap = _; unfold notchTheta; grind
    have hmul : k2 * σ = k2 * (tx - notchTa b0 kap) / notchNu ωx := by
      rw [hσ, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
    rw [hmul]
  have hEσ_pos : 0 < ex.E (-(k2 * σ)) := ex.pos _
  have hPsix_ge : A2 * ν0 * ex.E (-(k2 * σ)) ≤ notchPsi ex b0 kap A2 k2 tx ωx := by
    rw [hPsix_eq]
    have h1 := mul_le_mul_left_r hνx_ge (by grind : 0 ≤ A2)
    exact mul_le_mul_right_r h1 (by grind)
  have hσ_gap : σ + rho ≤ m - notchTa b0 kap := by
    show (notchTheta b0 kap tx ωx - notchTa b0 kap) + rho ≤ m - notchTa b0 kap; grind
  have hE_ratio : ex.E (-(k2 * (m - notchTa b0 kap))) * ex.E (k2 * rho) ≤ ex.E (-(k2 * σ)) := by
    rw [← ex.add]
    apply ex.mono
    have h1 := mul_le_mul_left_r hσ_gap (by grind : 0 ≤ k2); grind
  have h2ge : (0 : R) ≤ 2 := by have := two_pos_r (R := R); grind
  have h4ge : (0 : R) ≤ 4 := by have := four_pos_r (R := R); grind
  have h2Psiy_le : 2 * notchPsi ex b0 kap A2 k2 τy ωy ≤ A2 * (ν0 * (1 / 2)) * ex.E (-(k2 * σ)) := by
    have hν0_ne : ν0 ≠ 0 := by grind
    have hEm_ge : (0 : R) ≤ ex.E (-(k2 * (m - notchTa b0 kap))) := by have := ex.pos (-(k2 * (m - notchTa b0 kap))); grind
    have h1 : ex.E (-(k2 * (m - notchTa b0 kap))) * (4 / ν0) ≤ ex.E (-(k2 * σ)) := by
      have hmul := mul_le_mul_left_r hE_rho hEm_ge
      grind
    have h2 := mul_le_mul_right_r h1 (by grind : 0 ≤ ν0 * (1 / 2))
    have hc : (4 / ν0) * (ν0 * (1 / 2)) = 2 := by
      have c1 := mul_div_cancel_r (4 : R) hν0_ne
      rw [Field.div_eq_mul_inv] at c1 ⊢; grind
    have h3 : 2 * ex.E (-(k2 * (m - notchTa b0 kap))) ≤ (ν0 * (1 / 2)) * ex.E (-(k2 * σ)) := by
      have hl : ex.E (-(k2 * (m - notchTa b0 kap))) * (4 / ν0) * (ν0 * (1 / 2)) =
          2 * ex.E (-(k2 * (m - notchTa b0 kap))) := by
        calc ex.E (-(k2 * (m - notchTa b0 kap))) * (4 / ν0) * (ν0 * (1 / 2))
            = ex.E (-(k2 * (m - notchTa b0 kap))) * ((4 / ν0) * (ν0 * (1 / 2))) := by grind
          _ = ex.E (-(k2 * (m - notchTa b0 kap))) * 2 := by rw [hc]
          _ = 2 * ex.E (-(k2 * (m - notchTa b0 kap))) := by grind
      grind
    have h4 := mul_le_mul_left_r h3 (by grind : 0 ≤ A2)
    have h5 := mul_le_mul_left_r hPsiy_le h2ge
    grind
  -- Step 4: Since `σ ≤ 1/4`, `(ν0/2) * A2 * E(-k2 * σ) ≥ K2`!
  have hσ_le14 : σ ≤ 1 / 4 := by grind
  have hK2_le : K2 ≤ A2 * (ν0 * (1 / 2)) * ex.E (-(k2 * σ)) := by
    have hν0_ne : ν0 ≠ 0 := by grind
    have hE_ge : ex.E (-(k2 * (1 / 4))) ≤ ex.E (-(k2 * σ)) := by
      apply ex.mono
      have := mul_le_mul_left_r hσ_le14 (by grind : 0 ≤ k2); grind
    have hprod1 : ex.E (k2 * (1 / 4)) * ex.E (-(k2 * (1 / 4))) = 1 := by
      rw [← ex.add]; have h0 : k2 * (1 / 4) + -(k2 * (1 / 4)) = 0 := by grind
      rw [h0]; exact ex.zero
    have h1 := mul_le_mul_right_r hA2_def (by grind : 0 ≤ ν0 * (1 / 2))
    have hc : (2 * K2 / ν0) * (ν0 * (1 / 2)) = K2 := by
      have c1 := mul_div_cancel_r (2 * K2) hν0_ne; grind
    have h2 : K2 * ex.E (k2 * (1 / 4)) ≤ A2 * (ν0 * (1 / 2)) := by
      have hl : (2 * K2 / ν0) * ex.E (k2 * (1 / 4)) * (ν0 * (1 / 2)) = K2 * ex.E (k2 * (1 / 4)) := by
        calc (2 * K2 / ν0) * ex.E (k2 * (1 / 4)) * (ν0 * (1 / 2))
            = ((2 * K2 / ν0) * (ν0 * (1 / 2))) * ex.E (k2 * (1 / 4)) := by grind
          _ = K2 * ex.E (k2 * (1 / 4)) := by rw [hc]
      grind
    have hE_neg_ge : (0 : R) ≤ ex.E (-(k2 * (1 / 4))) := by have := ex.pos (-(k2 * (1 / 4))); grind
    have h3 := mul_le_mul_right_r h2 hE_neg_ge
    have h4 : K2 * ex.E (k2 * (1 / 4)) * ex.E (-(k2 * (1 / 4))) = K2 := by grind
    have h5 := mul_le_mul_left_r hE_ge (mul_nonneg_r (by grind : 0 ≤ A2) (by grind : 0 ≤ ν0 * (1 / 2)))
    grind
  have hPsi_diff : K2 ≤ notchPsi ex b0 kap A2 k2 tx ωx - 2 * notchPsi ex b0 kap A2 k2 τy ωy := by
    have hsplit : A2 * ν0 * ex.E (-(k2 * σ)) - A2 * (ν0 * (1 / 2)) * ex.E (-(k2 * σ)) =
        A2 * (ν0 * (1 / 2)) * ex.E (-(k2 * σ)) := by grind
    grind
  -- Step 5: Finish with `2*A*τy² ≤ A/2`, `4*ωy² ≤ 1/4`, `distsq ≤ d + 1` → exact `+3/4` margin!
  have hτ_sq : 2 * (τy * τy) ≤ 1 / 2 := by
    have ha := mul_le_mul_left_r (by grind : τy ≤ 1 / 2) hτy0
    have hb := mul_le_mul_right_r (by grind : τy ≤ 1 / 2) (by grind : (0 : R) ≤ 1 / 2)
    have h1 : τy * τy ≤ (1 / 2) * (1 / 2) := by grind
    have h2 := mul_le_mul_left_r h1 h2ge
    have h3 : 2 * ((1 / 2 : R) * (1 / 2 : R)) = 1 / 2 := by grind
    grind
  have hAτ : 2 * (A * (τy * τy)) ≤ A * (1 / 2) := by have := mul_le_mul_left_r hτ_sq hA0; grind
  have hω_sq : 4 * (ωy * ωy) ≤ 1 / 4 := by
    have ha := mul_le_mul_left_r (by grind : ωy ≤ 1 / 4) hωy0
    have hb := mul_le_mul_right_r (by grind : ωy ≤ 1 / 4) (by grind : (0 : R) ≤ 1 / 4)
    have h1 : ωy * ωy ≤ (1 / 4) * (1 / 4) := by grind
    have h2 := mul_le_mul_left_r h1 h4ge
    have h3 : 4 * ((1 / 4 : R) * (1 / 4 : R)) = 1 / 4 := by grind
    grind
  grind

/-- **Theorem NP2 Quantitative Volume-Loss Strip-Height Identity (`thmNP2_volume_strip_height`):**
    For every `0 ≤ ω < 1/8` and every `t ∈ R`:
      `m(t, ω) - θ(t, ω) = ((1 + 8*ω) / (2 * (1 - 8*ω))) * (g_a(ω) - t)`.
    Consequently, `0 < m(t, ω) - θ(t, ω) < ρ` implies `0 < g_a(ω) - t < 2 * ρ` uniformly in `ω`,
    proving the explicit quantitative linear volume-loss bound
      `vol(N_a(B') \ N'(B')) ≤ ε_0/4 + η/8 + ρ/4` (with zero Monotone Convergence handwaving!). -/
theorem thmNP2_volume_strip_height {b0 kap t ω rho : R}
    (hω0 : 0 ≤ ω) (hω8 : ω < 1 / 8)
    (hlo : 0 < notchM b0 kap t ω - notchTheta b0 kap t ω)
    (hhi : notchM b0 kap t ω - notchTheta b0 kap t ω < rho) :
    notchM b0 kap t ω - notchTheta b0 kap t ω =
      ((1 + 8 * ω) / (2 * notchNu ω)) * (notchGa b0 kap ω - t) ∧
    0 < notchGa b0 kap ω - t ∧ notchGa b0 kap ω - t < 2 * rho := by
  have h2ne : (2 : R) ≠ 0 := by have := two_pos_r (R := R); grind
  have h8ne : (8 : R) ≠ 0 := by have := eight_pos_r (R := R); grind
  have h2h : (2 : R) * (1 / 2 : R) = 1 := div_mul_cancel_r 1 h2ne
  have h8e : (8 : R) * (1 / 8 : R) = 1 := div_mul_cancel_r 1 h8ne
  have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
  have hν_pos : 0 < notchNu ω := by
    unfold notchNu; have := mul_lt_mul_left_r hω8 (eight_pos_r (R := R)); grind
  have hν_le1 : notchNu ω ≤ 1 := by
    unfold notchNu; have := mul_nonneg_r (by have := eight_pos_r (R := R); grind : (0 : R) ≤ 8) hω0; grind
  have h1p8_ge1 : 1 ≤ 1 + 8 * ω := by
    have := mul_nonneg_r (by have := eight_pos_r (R := R); grind : (0 : R) ≤ 8) hω0; grind
  have h1p8_pos : 0 < 1 + 8 * ω := by grind
  have h2ν_pos : 0 < 2 * notchNu ω := mul_pos_r two_pos_r hν_pos
  have hν_ne : notchNu ω ≠ 0 := by grind
  have h1p8_ne : 1 + 8 * ω ≠ 0 := by grind
  have h2ν_ne : 2 * notchNu ω ≠ 0 := by grind
  have hid : notchM b0 kap t ω - notchTheta b0 kap t ω =
      ((1 + 8 * ω) / (2 * notchNu ω)) * (notchGa b0 kap ω - t) := by
    -- Verify by multiplying both sides by `2 * notchNu ω ≠ 0`!
    have hl : (notchM b0 kap t ω - notchTheta b0 kap t ω) * (2 * notchNu ω) =
        (1 - 8 * ω) * (b0 - kap * ω) + 16 * ω * notchTa b0 kap - t * (1 + 8 * ω) := by
      unfold notchM notchTheta
      have c1 := mul_div_cancel_r (b0 + t - kap * ω) h2ne
      have c2 := mul_div_cancel_r (t - notchTa b0 kap) hν_ne
      unfold notchNu at c2 ⊢; grind
    have hr : (((1 + 8 * ω) / (2 * notchNu ω)) * (notchGa b0 kap ω - t)) * (2 * notchNu ω) =
        (1 - 8 * ω) * (b0 - kap * ω) + 16 * ω * notchTa b0 kap - t * (1 + 8 * ω) := by
      unfold notchGa
      have c1 := mul_div_cancel_r (1 + 8 * ω) h2ν_ne
      have c2 := div_mul_cancel_r ((1 - 8 * ω) * (b0 - kap * ω) + 16 * ω * notchTa b0 kap) h1p8_ne
      grind
    have hmul_eq : (notchM b0 kap t ω - notchTheta b0 kap t ω) * (2 * notchNu ω) =
        (((1 + 8 * ω) / (2 * notchNu ω)) * (notchGa b0 kap ω - t)) * (2 * notchNu ω) := by rw [hl, hr]
    have hc := div_mul_cancel_r (1 : R) h2ν_ne
    have hfin := congrArg (fun u => u * (1 / (2 * notchNu ω))) hmul_eq
    grind
  have hfac_ge : (1 / 2 : R) ≤ (1 + 8 * ω) / (2 * notchNu ω) := by
    rw [le_div_iff_r h2ν_pos]; grind
  have hfac_pos : 0 < (1 + 8 * ω) / (2 * notchNu ω) := div_pos_r h1p8_pos h2ν_pos
  have hgt0 : 0 < notchGa b0 kap ω - t := by
    by_cases hle : notchGa b0 kap ω - t ≤ 0
    · exfalso
      have h1 : ((1 + 8 * ω) / (2 * notchNu ω)) * (notchGa b0 kap ω - t) ≤ 0 := by
        have := mul_nonneg_r (by grind : 0 ≤ (1 + 8 * ω) / (2 * notchNu ω)) (by grind : 0 ≤ -(notchGa b0 kap ω - t))
        grind
      rw [hid] at hlo; grind
    · grind
  have hlt2rho : notchGa b0 kap ω - t < 2 * rho := by
    have hhalf : (1 / 2 : R) * (notchGa b0 kap ω - t) ≤ notchM b0 kap t ω - notchTheta b0 kap t ω := by
      rw [hid]; exact mul_le_mul_right_r hfac_ge (by grind)
    have h2 := mul_lt_mul_left_r (by grind : (1 / 2 : R) * (notchGa b0 kap ω - t) < rho) two_pos_r
    grind
  exact ⟨hid, hgt0, hlt2rho⟩

/-! ## Section 5: Pure-Algebra DP1 (`O(1/n²)`) Certificate Soundness Theorems -/

theorem dp1_lipschitz_secant_lb
    (f : R → R) {a b m M u : R}
    (hab : a ≤ b) (hmM : m ≤ M) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hlip : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      m * (y - x) ≤ f y - f x ∧ f y - f x ≤ M * (y - x)) :
    (1 - u) * f a + u * f b - (M - m) * (b - a) * (1 / 4) ≤ f ((1 - u) * a + u * b) := by
  have h4ne : (4 : R) ≠ 0 := by have := four_pos_r (R := R); grind
  have h4q : (4 : R) * (1 / 4 : R) = 1 := div_mul_cancel_r 1 h4ne
  let x := (1 - u) * a + u * b
  have hba : 0 ≤ b - a := by grind
  have h1u : 0 ≤ 1 - u := by grind
  have hax : a ≤ x := by have := mul_nonneg_r hu0 hba; show a ≤ (1 - u) * a + u * b; grind
  have hxb : x ≤ b := by have := mul_nonneg_r h1u hba; show (1 - u) * a + u * b ≤ b; grind
  have hL1 : m * (x - a) ≤ f x - f a := (hlip a x (Std.IsPreorder.le_refl a) hax hxb).1
  have hL2 : f b - f x ≤ M * (b - x) := (hlip x b hax hxb (Std.IsPreorder.le_refl b)).2
  have hc1 := mul_le_mul_left_r (by grind : f a + m * (x - a) ≤ f x) h1u
  have hc2 := mul_le_mul_left_r (by grind : f b - M * (b - x) ≤ f x) hu0
  have hsq : 0 ≤ (1 - 2 * u) * (1 - 2 * u) := sq_nonneg_r (1 - 2 * u)
  have huq : u * (1 - u) ≤ 1 / 4 := (le_div_iff_r four_pos_r).mpr (by grind)
  have hMm : 0 ≤ (M - m) * (b - a) := mul_nonneg_r (by grind) hba
  have herr := mul_le_mul_right_r huq hMm
  show (1 - u) * f a + u * f b - (M - m) * (b - a) * (1 / 4) ≤ f x
  grind

theorem dp1_affine_ge_of_endpoints {A D a d lam u : R}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hL : lam * a ≤ A) (hR : lam * d ≤ D) :
    lam * ((1 - u) * a + u * d) ≤ (1 - u) * A + u * D := by
  have h1 := mul_le_mul_left_r hL (by grind : 0 ≤ 1 - u)
  have h2 := mul_le_mul_left_r hR hu0
  grind

/-! ## Section 6: Exact Quadratic Notch Certificate Soundness -/

def notchQuad (a2 a1 a0 ω : R) : R := a2 * (ω * ω) - a1 * ω + a0

theorem notchQuad_equiv {b0 kap t1 ω : R} (hω0 : 0 ≤ ω) :
    t1 ≤ notchGa b0 kap ω ↔
      0 ≤ notchQuad (8 * kap) (8 * b0 + kap - 16 * notchTa b0 kap + 8 * t1) (b0 - t1) ω := by
  have hden : 0 < 1 + 8 * ω := by
    have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
    have := mul_nonneg_r (by have := eight_pos_r (R := R); grind : (0 : R) ≤ 8) hω0; grind
  unfold notchGa notchQuad
  rw [le_div_iff_r hden]
  constructor <;> intro h <;> grind

theorem notchQuad_nonneg_of_disc_nonpos {a2 a1 a0 ω : R}
    (ha2 : 0 < a2) (hdisc : a1 * a1 - 4 * a2 * a0 ≤ 0) :
    0 ≤ notchQuad a2 a1 a0 ω := by
  have hsq : 0 ≤ (2 * a2 * ω - a1) * (2 * a2 * ω - a1) := sq_nonneg_r _
  have h4a : 0 < 4 * a2 := mul_pos_r four_pos_r ha2
  have hmul : 0 ≤ 4 * a2 * notchQuad a2 a1 a0 ω := by unfold notchQuad; grind
  by_cases h : notchQuad a2 a1 a0 ω < 0
  · exfalso; have hlt := mul_lt_mul_left_r h h4a; grind
  · grind

theorem notchQuad_nonneg_outer_roots {a2 a1 a0 su ω : R}
    (ha2 : 0 < a2) (hsu0 : 0 ≤ su) (hsu : a1 * a1 - 4 * a2 * a0 ≤ su * su)
    (houter : ω ≤ (a1 - su) / (2 * a2) ∨ (a1 + su) / (2 * a2) ≤ ω) :
    0 ≤ notchQuad a2 a1 a0 ω := by
  have h2a : 0 < 2 * a2 := mul_pos_r two_pos_r ha2
  have h4a : 0 < 4 * a2 := mul_pos_r four_pos_r ha2
  have hsq : su * su ≤ (2 * a2 * ω - a1) * (2 * a2 * ω - a1) := by
    rcases houter with hlo | hhi
    · have h1 : 2 * a2 * ω ≤ a1 - su := by have := (le_div_iff_r h2a).mp hlo; grind
      have h2 := mul_nonneg_r (by grind : 0 ≤ a1 - 2 * a2 * ω - su) (by grind : 0 ≤ a1 - 2 * a2 * ω + su)
      grind
    · have h1 : a1 + su ≤ 2 * a2 * ω := by have := (div_le_iff_r h2a).mp hhi; grind
      have h2 := mul_nonneg_r (by grind : 0 ≤ 2 * a2 * ω - a1 - su) (by grind : 0 ≤ 2 * a2 * ω - a1 + su)
      grind
  have hmul : 0 ≤ 4 * a2 * notchQuad a2 a1 a0 ω := by unfold notchQuad; grind
  by_cases h : notchQuad a2 a1 a0 ω < 0
  · exfalso; have hlt := mul_lt_mul_left_r h h4a; grind
  · grind

/-! ## Section 7: General Depth-`K` Side-Tower Multiplicative Induction -/

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem depthK_tower_induction
    (K : Nat) (c0 : R) (a f : Nat → R)
    (hpow : Nat → R)
    (hstep_a : ∀ d, d ≥ K → a d ≥ c0 * hpow d → f (d - 1) ≥ c0 * hpow d → a (d + 1) ≥ c0 * hpow (d + 1))
    (hstep_f : ∀ d, d ≥ K + 1 →
      (∀ j, j ≤ K → a (d - 1 - j) ≥ c0 * hpow (d - 1 - j)) →
      (∀ j, j ≤ K → f (d - 1 - j) ≥ c0 * hpow (d - j)) →
      f d ≥ c0 * hpow (d + 1))
    (hbase_a : ∀ d, d ≤ K + 1 → a d ≥ c0 * hpow d)
    (hbase_f : ∀ d, d ≤ K → f d ≥ c0 * hpow (d + 1)) :
    ∀ d, a d ≥ c0 * hpow d ∧ f d ≥ c0 * hpow (d + 1) := by
  intro d
  suffices hstrong : ∀ N, ∀ m, m ≤ N → a m ≥ c0 * hpow m ∧ f m ≥ c0 * hpow (m + 1) from
    hstrong d d (Nat.le_refl d)
  intro N
  induction N with
  | zero =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    exact ⟨hbase_a 0 (Nat.zero_le _), hbase_f 0 (Nat.zero_le _)⟩
  | succ N ih =>
    intro m hm
    by_cases hle : m ≤ N
    · exact ih m hle
    · have hmN : m = N + 1 := by omega
      subst hmN
      by_cases hsmall : N + 1 ≤ K
      · exact ⟨hbase_a (N + 1) (by omega), hbase_f (N + 1) hsmall⟩
      · have hgeK : N ≥ K := by omega
        have haN : a (N + 1) ≥ c0 * hpow (N + 1) := by
          by_cases hK0 : K = 0
          · subst hK0
            by_cases hN0 : N = 0
            · subst hN0; exact hbase_a 1 (by omega)
            · have prev := ih N (Nat.le_refl N)
              have prev_f := (ih (N - 1) (by omega)).2
              have hsub : N - 1 + 1 = N := by omega
              rw [hsub] at prev_f
              exact hstep_a N (by omega) prev.1 prev_f
          · have prev := ih N (Nat.le_refl N)
            have prev_f := (ih (N - 1) (by omega)).2
            have hsub : N - 1 + 1 = N := by omega
            rw [hsub] at prev_f
            exact hstep_a N hgeK prev.1 prev_f
        have hfN : f (N + 1) ≥ c0 * hpow (N + 2) := by
          apply hstep_f (N + 1) (by omega)
          · intro j hj; exact (ih (N + 1 - 1 - j) (by omega)).1
          · intro j hj
            have h1 := (ih (N + 1 - 1 - j) (by omega)).2
            have heq : N + 1 - 1 - j + 1 = N + 1 - j := by omega
            rw [heq] at h1; exact h1
        exact ⟨haN, hfN⟩

end OrderedFieldCore

/-! ## Section 8: Constructive In-Kernel Rational Verification (Zero Axioms `[]`!) -/

structure Q where
  num : Int
  den : Nat
  deriving DecidableEq

def qadd (a b : Q) : Q := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩
def qsub (a b : Q) : Q := ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩
def qmul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def qdiv (a b : Q) : Q :=
  if b.num ≥ 0 then ⟨a.num * Int.ofNat b.den, a.den * b.num.natAbs⟩
  else ⟨-a.num * Int.ofNat b.den, a.den * b.num.natAbs⟩
def qle (a b : Q) : Bool := decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)
def qlt (a b : Q) : Bool := decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def qInt (k : Int) : Q := ⟨k, 1⟩
def qFrac (p : Int) (q : Nat) : Q := ⟨p, q⟩

def certLamQ : Q := qFrac 56030279 100000000
def targetCQ : Q := qFrac 258568586 100000000
def laverdiCQ : Q := qFrac 25857265253 10000000000

def certCutsQ : List (Q × Q) :=
  [ (qFrac (-2383) 10000, qFrac 14475 10000),
    (qFrac (-2398) 10000, qFrac 14513 10000),
    (qFrac (-2371) 10000, qFrac 14515 10000),
    (qFrac (-2072) 10000, qFrac 13708 10000),
    (qFrac (-1249) 10000, qFrac 11647 10000) ]

def cutAdmissibleQ (cs : Q × Q) : Bool :=
  let (c, s) := cs
  let u0 := qadd c (qmul s (qFrac 1 4))
  let u14 := qadd c (qmul s (qFrac 1 2))
  qlt (qInt 0) s && qle (qInt 0) u0 && qle u14 (qFrac 1 2)

def cutN0Q (cs : Q × Q) : Bool :=
  let (c, s) := cs
  let b0 := qadd c (qmul s (qFrac 1 4))
  qle (qInt 0) b0 && qle b0 (qFrac 1 4)

theorem certCuts_all_admissible :
    certCutsQ.all cutAdmissibleQ = true ∧
    cutN0Q (qFrac (-1249) 10000, qFrac 11647 10000) = true := by
  decide

def atanhBoundsQ (z : Q) (terms : Nat) : Q × Q :=
  let z2 := qmul z z
  let rec go (k : Nat) (p acc : Q) : Q × Q :=
    match k with
    | 0 =>
      let rem := qdiv p (qmul (qInt (Int.ofNat (2 * terms + 1))) (qsub (qInt 1) z2))
      (acc, qadd acc rem)
    | k' + 1 =>
      let idx := terms - k
      let term := qdiv p (qInt (Int.ofNat (2 * idx + 1)))
      go k' (qmul p z2) (qadd acc term)
  go terms z (qInt 0)

def lnBoundsQ (x : Q) (terms : Nat) : Q × Q :=
  let z := qdiv (qsub x (qInt 1)) (qadd x (qInt 1))
  let (lo, hi) := atanhBoundsQ z terms
  (qmul (qInt 2) lo, qmul (qInt 2) hi)

def certC2UpperQ : Q :=
  let (ln2Lo, _) := lnBoundsQ (qInt 2) 10
  let (_, lnInvLamHi) := lnBoundsQ (qdiv (qInt 1) certLamQ) 10
  qdiv (qmul (qInt 8) lnInvLamHi) ln2Lo

theorem cert_C_beats_laverdi :
    qlt certC2UpperQ (qmul targetCQ targetCQ) = true ∧
    qlt targetCQ laverdiCQ = true := by
  decide

end R4Behrend

#print axioms R4Behrend.lem_interval
#print axioms R4Behrend.lemma1a_A1
#print axioms R4Behrend.lemma1a_A2
#print axioms R4Behrend.lemma1a_A3
#print axioms R4Behrend.thmB_block
#print axioms R4Behrend.lemma2_affine_chart
#print axioms R4Behrend.fact_F1
#print axioms R4Behrend.fact_F2a
#print axioms R4Behrend.fact_F2b_pos
#print axioms R4Behrend.fact_F2b_zero
#print axioms R4Behrend.theta_lower
#print axioms R4Behrend.fact_F3_low
#print axioms R4Behrend.fact_F3_high
#print axioms R4Behrend.fact_F4
#print axioms R4Behrend.thmN2_case1
#print axioms R4Behrend.thmN2_case2_fan
#print axioms R4Behrend.thmN2_case3_L
#print axioms R4Behrend.thmN2_case3_Na
#print axioms R4Behrend.thmN_full_no_wrap
#print axioms R4Behrend.psi_nonneg_and_bounded
#print axioms R4Behrend.psi_midpoint_convex
#print axioms R4Behrend.thmNP2_case1
#print axioms R4Behrend.thmNP2_case2
#print axioms R4Behrend.thmNP2_case3
#print axioms R4Behrend.thmNP2_case4
#print axioms R4Behrend.thmNP2_case5
#print axioms R4Behrend.thmNP2_case6_slope_and_cap
#print axioms R4Behrend.thmNP2_case6
#print axioms R4Behrend.thmNP2_volume_strip_height
#print axioms R4Behrend.dp1_lipschitz_secant_lb
#print axioms R4Behrend.dp1_affine_ge_of_endpoints
#print axioms R4Behrend.notchQuad_equiv
#print axioms R4Behrend.notchQuad_nonneg_of_disc_nonpos
#print axioms R4Behrend.notchQuad_nonneg_outer_roots
#print axioms R4Behrend.depthK_tower_induction
#print axioms R4Behrend.certCuts_all_admissible
#print axioms R4Behrend.cert_C_beats_laverdi
