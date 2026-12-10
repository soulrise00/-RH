import Mathlib
/-! Q73: tail sum Σ k^{-5/2} used in lem:typeIgen (ii).
Key step: for 0 < a, b² = a² + 1:  1/b⁵ ≤ (2/3)(1/a³ - 1/b³),
hence Σ_{k=m+1}^{m+M} k^{-5/2} ≤ (2/3) m^{-3/2} - (2/3)(m+M)^{-3/2}. -/

theorem term_bound52 (a b : ℝ) (ha : 0 < a) (hb2 : b^2 = a^2 + 1) (hb : 0 < b) :
    1 / b^5 ≤ 2/3 * (1/a^3 - 1/b^3) := by
  have hab : a < b := by nlinarith
  have h1 : (b - a) * (a + b) = 1 := by nlinarith
  -- need 3 a^3 ≤ 2 b^2 (b^3 - a^3)
  have key : 3 * a^3 ≤ 2 * b^2 * (b^3 - a^3) := by
    have e : b^3 - a^3 = (b - a) * (b^2 + a*b + a^2) := by ring
    -- multiply by (a+b): 3a^3(a+b) ≤ 2b^2(b^2+ab+a^2)
    have hsum : 0 < a + b := by linarith
    have target : 3 * a^3 * (a + b) ≤ 2 * b^2 * (b^2 + a*b + a^2) := by
      nlinarith [mul_pos ha hb, sq_nonneg (b - a), mul_pos (mul_pos ha ha) hb,
        mul_pos (mul_pos ha hb) hb, pow_pos ha 3, pow_pos hb 3, mul_pos (mul_pos ha ha) ha]
    rw [e]
    have : 2 * b ^ 2 * ((b - a) * (b ^ 2 + a * b + a ^ 2)) * (a + b)
        = 2 * b^2 * (b^2 + a*b + a^2) := by
      have : 2 * b ^ 2 * ((b - a) * (b ^ 2 + a * b + a ^ 2)) * (a + b)
          = 2 * b^2 * (b^2 + a*b + a^2) * ((b - a) * (a + b)) := by ring
      rw [this, h1, mul_one]
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : 2/3 * (1/a^3 - 1/b^3) * b^5 = 2 * b^2 * (b^3 - a^3) / (3 * a^3) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  linarith

theorem tail_five_halves (m : ℕ) (hm : 1 ≤ m) (M : ℕ) :
    ∑ i ∈ Finset.range M, ((m + 1 + i : ℕ) : ℝ) ^ (-(5:ℝ)/2)
      ≤ 2/3 * (m:ℝ) ^ (-(3:ℝ)/2) - 2/3 * ((m + M : ℕ):ℝ) ^ (-(3:ℝ)/2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hk : (1:ℝ) ≤ ((m + M : ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ m + M)
    set x : ℝ := ((m + M : ℕ):ℝ) with hx
    have hcast : ((m + 1 + M : ℕ):ℝ) = x + 1 := by simp [hx]; ring
    have hcast2 : ((m + (M+1) : ℕ):ℝ) = x + 1 := by simp [hx]; ring
    rw [hcast, hcast2]
    have ha : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < Real.sqrt (x+1) := Real.sqrt_pos.mpr (by linarith)
    have hb2 : (Real.sqrt (x+1))^2 = (Real.sqrt x)^2 + 1 := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have tb := term_bound52 _ _ ha hb2 hb
    have ep : ∀ (y : ℝ) (n : ℕ), 0 ≤ y → y ^ (-((n:ℝ))/2) = 1 / (Real.sqrt y)^n := by
      intro y n hy
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy,
        show (1/2:ℝ) * (n:ℝ) = (n:ℝ)/2 by ring, neg_div, Real.rpow_neg hy, one_div]
    have e5 := ep (x+1) 5 (by linarith)
    have e3a := ep (x+1) 3 (by linarith)
    have e3b := ep x 3 (by linarith)
    have e3m := ep (m:ℝ) 3 (by positivity)
    push_cast at e5 e3a e3b e3m
    rw [e5, e3a]
    rw [e3b, e3m] at ih
    rw [e3m]
    linarith

#print axioms term_bound52
#print axioms tail_five_halves
