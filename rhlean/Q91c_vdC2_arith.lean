import Mathlib
/-! Q91c: arithmetic endgame of lem:vdC2 (van der Corput 2nd derivative).
 s = λ^{1/2}, A = α(b−a), p = 2/π. -/

open Real

/-- Case λ ≤ 1/4 (s ≤ 1/2): with M ≤ A s² + 2 intervals I_m, the paper's count
 M(2δ/λ+1) + (M+1)·2/(πδ) is ≤ 4 A s + 9/s. -/
theorem vdC2_arith (A M s : ℝ) (hA : 0 ≤ A) (hM0 : 0 ≤ M) (hs : 0 < s) (hs2 : s ≤ 1/2)
    (hM : M ≤ A * s^2 + 2) :
    M * (2 * s / s^2 + 1) + (M + 1) * (2 / (π * s)) ≤ 4 * A * s + 9 / s := by
  have hpi : 3 < π := pi_gt_three
  set p := 2 / π with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  have e1 : 2 * s / s^2 = 2 / s := by field_simp
  have e2 : 2 / (π * s) = p / s := by rw [hp]; field_simp
  rw [e1, e2]
  have key : M * (2 + s) + (M + 1) * p ≤ 4 * A * s^2 + 9 := by
    have h1 : M * (2 + s + p) ≤ (A * s^2 + 2) * (2 + s + p) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    have h2 : A * s^2 * (2 + s + p) ≤ A * s^2 * (7/2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have lhs : M * (2 / s + 1) + (M + 1) * (p / s) = (M * (2 + s) + (M + 1) * p) / s := by
    field_simp
  have rhs : 4 * A * s + 9 / s = (4 * A * s^2 + 9) / s := by field_simp
  rw [lhs, rhs]
  exact div_le_div_of_nonneg_right key hs.le

/-- Case λ > 1/4 (s > 1/2): trivial bound b−a+1 ≤ 2(b−a) ≤ 4α(b−a)s. -/
theorem vdC2_trivial (α L s : ℝ) (hα : 1 ≤ α) (hL : 1 ≤ L) (hs : 1/2 < s) :
    L + 1 ≤ 4 * α * L * s := by
  have : 2 * L ≤ 4 * α * L * s := by
    have h1 : 1 ≤ α * (2 * s) := by nlinarith
    nlinarith
  linarith

#print axioms vdC2_arith
#print axioms vdC2_trivial
