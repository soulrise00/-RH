import Mathlib
/-! Q74: real-K0 combination steps for the tail sums in lem:typeIgen (ii).
(a) n = ⌊K0⌋ ≥ 1, K0 < n+1  ⇒  2/√n ≤ 3/√K0   (from 4K0 < 8n ≤ 9n).
(b) 0 < K0 < m, 1 ≤ m  ⇒  1/(√m)^5 + (2/3)/(√m)^3 ≤ (5/3)/(√K0)^3. -/

theorem tail32_realK0 (K0 : ℝ) (n : ℕ) (hn : 1 ≤ n) (hK0 : 0 < K0) (hK : K0 < (n:ℝ) + 1) :
    2 / Real.sqrt n ≤ 3 / Real.sqrt K0 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 4 * K0 ≤ 9 * (n:ℝ) := by linarith
  have hs : Real.sqrt (4 * K0) ≤ Real.sqrt (9 * n) := Real.sqrt_le_sqrt h4
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)] at hs
  have e4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e4, e9] at hs
  have pn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have pk : 0 < Real.sqrt K0 := Real.sqrt_pos.mpr hK0
  rw [div_le_div_iff₀ pn pk]
  linarith

theorem tail52_realK0 (K0 m : ℝ) (hK0 : 0 < K0) (hm : 1 ≤ m) (hK : K0 < m) :
    1 / (Real.sqrt m)^5 + (2/3) / (Real.sqrt m)^3 ≤ (5/3) / (Real.sqrt K0)^3 := by
  set a := Real.sqrt K0
  set b := Real.sqrt m
  have pa : 0 < a := Real.sqrt_pos.mpr hK0
  have hab : a ≤ b := Real.sqrt_le_sqrt hK.le
  have hb1 : 1 ≤ b := by
    have := Real.sqrt_le_sqrt hm; simpa [b] using this
  have pb : 0 < b := by linarith
  have h1 : 1 / b^5 ≤ 1 / b^3 := by
    apply one_div_le_one_div_of_le (by positivity)
    have : b^3 * 1 ≤ b^3 * b^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    nlinarith
  have h2 : (5/3) / b^3 ≤ (5/3) / a^3 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ pa.le hab 3
  have : 1 / b^3 + (2/3) / b^3 = (5/3) / b^3 := by ring
  linarith

#print axioms tail32_realK0
#print axioms tail52_realK0
