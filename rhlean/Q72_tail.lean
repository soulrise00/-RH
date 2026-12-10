import Mathlib
/-! Q72: tail-sum inequalities used in lem:typeIgen (ii).
Key step: for 0 < a, b² = a² + 1:  1/b³ ≤ 2(1/a - 1/b)   (a=√(k-1), b=√k),
hence Σ_{k=n+1}^{n+M} k^{-3/2} ≤ 2 n^{-1/2} by telescoping. -/

theorem term_bound (a b : ℝ) (ha : 0 < a) (hb2 : b^2 = a^2 + 1) (hb : 0 < b) :
    1 / b^3 ≤ 2 * (1/a - 1/b) := by
  have hab : a < b := by nlinarith
  have key : a * b ≤ 2 * b^2 * (b - a) * b := by
    -- (b-a)(a+b)=1, so 2b^2(b-a) ≥ a  ⇔ 2b^2 ≥ a(a+b)
    have h1 : (b - a) * (a + b) = 1 := by nlinarith
    nlinarith [mul_pos ha hb, mul_pos hb hb, h1, sq_nonneg (b - a)]
  rw [div_le_iff₀ (by positivity)]
  have : 2 * (1/a - 1/b) * b^3 = 2 * b^2 * (b - a) / a := by
    field_simp
  rw [this, le_div_iff₀ ha]
  nlinarith [mul_pos ha hb]

theorem tail_three_halves (n : ℕ) (hn : 1 ≤ n) (M : ℕ) :
    ∑ i ∈ Finset.range M, ((n + 1 + i : ℕ) : ℝ) ^ (-(3:ℝ)/2)
      ≤ 2 * (n:ℝ) ^ (-(1:ℝ)/2) - 2 * ((n + M : ℕ):ℝ) ^ (-(1:ℝ)/2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hk : (1:ℝ) ≤ ((n + M : ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n + M)
    set x : ℝ := ((n + M : ℕ):ℝ) with hx
    have hcast : ((n + 1 + M : ℕ):ℝ) = x + 1 := by simp [hx]; ring
    have hcast2 : ((n + (M+1) : ℕ):ℝ) = x + 1 := by simp [hx]; ring
    rw [hcast, hcast2]
    have ha : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
    have hb2 : (Real.sqrt (x+1))^2 = (Real.sqrt x)^2 + 1 := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have tb := term_bound _ _ ha hb2 hb
    have e1 : (x+1) ^ (-(3:ℝ)/2) = 1 / (Real.sqrt (x+1))^3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        show (1/2:ℝ) * ((3:ℕ):ℝ) = 3/2 by norm_num, neg_div, Real.rpow_neg (by linarith), one_div]
    have e2 : ∀ y : ℝ, 0 ≤ y → y ^ (-(1:ℝ)/2) = 1 / Real.sqrt y := by
      intro y hy
      rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hy]; simp [one_div]
    rw [e1, e2 _ (by linarith)]
    rw [e2 _ (by linarith)] at ih
    rw [e2 _ (by positivity)]
    rw [e2 _ (by positivity)] at ih
    linarith

#print axioms term_bound
#print axioms tail_three_halves
