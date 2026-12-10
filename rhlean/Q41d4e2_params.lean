import Mathlib
open Real MeasureTheory Set


/-- x e^{1-x} is monotone on (0,1]. -/
theorem fexp_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x * exp (1 - x) ≤ y * exp (1 - y) := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hlog : 1 - (y/x)⁻¹ ≤ log (y/x) := Real.one_sub_inv_le_log_of_pos (by positivity)
  have hinv : (y/x)⁻¹ = x/y := by field_simp
  have h1 : y - x ≤ 1 - x/y := by
    have : 1 - x/y = (y - x)/y := by field_simp
    rw [this, le_div_iff₀ hy0]; nlinarith
  have h2 : exp (y - x) ≤ y/x := by
    calc exp (y - x) ≤ exp (log (y/x)) := Real.exp_le_exp.mpr (by rw [hinv] at hlog; linarith)
      _ = y/x := Real.exp_log (by positivity)
  have h3 : x * exp (y - x) ≤ y := by rw [le_div_iff₀ hx] at h2; linarith
  have h4 : x * exp (1 - x) = x * exp (y - x) * exp (1 - y) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [h4]; exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- x e^{1-x} is antitone on [1,∞). -/
theorem fexp_anti {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    y * exp (1 - y) ≤ x * exp (1 - x) := by
  have hx0 : 0 < x := by linarith
  have h1 : y/x - 1 ≤ y - x := by
    have : y/x - 1 = (y - x)/x := by field_simp
    rw [this, div_le_iff₀ hx0]; nlinarith
  have h2 : y/x ≤ exp (y - x) := by
    have := Real.add_one_le_exp (y/x - 1)
    have h := Real.exp_le_exp.mpr h1
    linarith
  have h3 : y ≤ x * exp (y - x) := by rw [div_le_iff₀ hx0] at h2; linarith
  have h4 : x * exp (1 - x) = x * exp (y - x) * exp (1 - y) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [h4]; exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- Q41d-4e(ii): parameter choice for thm:Gint step (3).
  κ>1, λ>κ, c,L>0, κcL ≤ m ≤ κcL+1 (e.g. m=⌈κcL⌉), b*=(1+λ/κ)/2 ≤ cL(λ-κ)/2. Then
  cL ≤ m ≤ λcL, and with a=cL/m, b=λcL/m:  a e^{1-a} ≤ (1/κ)e^{1-1/κ},  b e^{1-b} ≤ b* e^{1-b*}. -/
theorem gint_params (c L κ lam m : ℝ) (hc : 0 < c) (hL : 0 < L) (hκ : 1 < κ) (hκl : κ < lam)
    (hm1 : κ*c*L ≤ m) (hm2 : m ≤ κ*c*L + 1)
    (hbig : (1 + lam/κ)/2 ≤ c*L*(lam-κ)/2) :
    c*L ≤ m ∧ m ≤ lam*(c*L) ∧
    (c*L/m) * exp (1 - c*L/m) ≤ (1/κ) * exp (1 - 1/κ) ∧
    (lam*(c*L)/m) * exp (1 - lam*(c*L)/m)
      ≤ ((1 + lam/κ)/2) * exp (1 - (1 + lam/κ)/2) := by
  have hcL : 0 < c*L := mul_pos hc hL
  have hκ0 : 0 < κ := by linarith
  have hbs1 : 1 ≤ (1 + lam/κ)/2 := by
    have : 1 ≤ lam/κ := by rw [le_div_iff₀ hκ0]; linarith
    linarith
  have hm0 : 0 < m := by nlinarith
  have hA : c*L ≤ m := by nlinarith
  have hB : m ≤ lam*(c*L) := by nlinarith
  refine ⟨hA, hB, ?_, ?_⟩
  · apply fexp_mono (by positivity)
    · rw [div_le_div_iff₀ hm0 hκ0]; nlinarith
    · rw [div_le_one hκ0]; linarith
  · apply fexp_anti hbs1
    rw [le_div_iff₀ hm0]
    have e : (1 + lam/κ)/2 * κ = (κ + lam)/2 := by field_simp
    have : (1 + lam/κ)/2 * m ≤ (1 + lam/κ)/2 * (κ*c*L + 1) :=
      mul_le_mul_of_nonneg_left hm2 (by linarith)
    have e2 : (1 + lam/κ)/2 * (κ*c*L + 1) = (κ + lam)/2 * (c*L) + (1 + lam/κ)/2 := by
      rw [mul_add, mul_one, ← e]; ring
    nlinarith

#print axioms gint_params

