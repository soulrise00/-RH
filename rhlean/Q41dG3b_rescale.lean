import Mathlib

/-- Q41d-G3b: rescaling the combined inequality of step23_combined by r^{ν+1}
  into the step-(4) form  ‖c‖ ≤ Σ A_i x_i^ν. -/
theorem rescale_step4 (ν : ℕ) (r r3 r4 a b q C M1 M2 M V c0 : ℝ)
    (hr : 0 < r) (hr3 : 0 < r3) (hr4 : 0 < r4) (ha : 0 < a) (hb : 0 < b)
    (h : c0 / r ^ (ν + 1) - M1 / r3 ^ ν
      ≤ 2*C * (1/a)^((ν:ℝ)+1) + M2 / r4 ^ ν
        + 2 * (M * (2 * b^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1)) + M * (b^ν)⁻¹ * V)) :
    c0 ≤ (M1*r) * (r/r3)^ν + (M2*r) * (r/r4)^ν + (2*C*(r/a)) * (r/a)^ν
        + (4*M*(r*q/b)) * (r*q/b)^ν + (2*M*V*r) * (r/b)^ν := by
  have hn : ((ν:ℝ)+1) = ((ν+1 : ℕ) : ℝ) := by push_cast; ring
  rw [hn, Real.rpow_neg hb.le, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at h
  have hrn : 0 < r ^ (ν+1) := pow_pos hr _
  have h' : c0 ≤ (2*C * (1/a)^(ν+1) + M2 / r4 ^ ν
        + 2 * (M * (2 * (b^(ν+1))⁻¹ * q^(ν+1)) + M * (b^ν)⁻¹ * V) + M1 / r3 ^ ν) * r^(ν+1) := by
    rw [← div_le_iff₀ hrn]; linarith
  refine le_trans h' (le_of_eq ?_)
  simp only [div_pow, mul_pow, pow_succ]
  field_simp
  ring

#print axioms rescale_step4
