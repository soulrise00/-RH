import Mathlib
open Real MeasureTheory Set

/-- Q41d-G1d(a): ratio bookkeeping. For α>1, x≥0: ((α-1+x)/(α-1))^ν ≤ exp(ν x/(α-1)). -/
theorem ratio_pow_le_exp (ν : ℕ) {α x : ℝ} (hα : 1 < α) (hx : 0 ≤ x) :
    ((α - 1 + x)/(α - 1))^ν ≤ exp ((ν:ℝ) * x / (α - 1)) := by
  have hc : 0 < α - 1 := by linarith
  have h1 : (α - 1 + x)/(α - 1) = 1 + x/(α-1) := by field_simp
  have h2 : 0 ≤ 1 + x/(α-1) := by positivity
  rw [h1, show (ν:ℝ) * x / (α - 1) = ν * (x/(α-1)) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ h2 (by linarith [add_one_le_exp (x/(α-1))]) ν

/-- Q41d-G1d(b): I-part. If |g| ≤ 2C e^{θu} - b on S (S measurable), w ≥ 0, and
  e^{θu}w, b w, g w integrable on S, then ∫_S |g| w ≤ 2C ∫_S e^{θu} w - ∫_S b w. -/
theorem inner_part_onesided (g b w : ℝ → ℝ) (C θ : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hw : ∀ u ∈ S, 0 ≤ w u) (hgb : ∀ u ∈ S, |g u| ≤ 2*C*exp (θ*u) - b u)
    (hI1 : IntegrableOn (fun u => exp (θ*u) * w u) S)
    (hI2 : IntegrableOn (fun u => b u * w u) S)
    (hI3 : IntegrableOn (fun u => g u * w u) S) :
    ∫ u in S, |g u| * w u ≤ 2*C * (∫ u in S, exp (θ*u) * w u) - ∫ u in S, b u * w u := by
  have hA : IntegrableOn (fun u => |g u| * w u) S := by
    have hn : IntegrableOn (fun u => ‖g u * w u‖) S := hI3.norm
    refine IntegrableOn.congr_fun hn (fun u hu => ?_) hS
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw u hu)]
  have hR : IntegrableOn (fun u => 2*C*(exp (θ*u) * w u) - b u * w u) S :=
    (hI1.const_mul (2*C)).sub hI2
  have hmono : ∫ u in S, |g u| * w u ≤ ∫ u in S, (2*C*(exp (θ*u) * w u) - b u * w u) := by
    refine setIntegral_mono_on hA hR hS (fun u hu => ?_)
    have := mul_le_mul_of_nonneg_right (hgb u hu) (hw u hu)
    linarith
  rw [integral_sub (hI1.const_mul (2*C)) hI2, integral_const_mul] at hmono
  exact hmono

#print axioms ratio_pow_le_exp
#print axioms inner_part_onesided
