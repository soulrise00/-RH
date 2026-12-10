import Mathlib
open Real MeasureTheory Set

/-- Q41d-G1: change of variables X = e^u on (1,∞):
  ∫_{(1,∞)} φ(log X) / X dX = ∫_{(0,∞)} φ(u) du  (no integrability hypothesis:
  both sides are Bochner integrals, equal also when not integrable). -/
theorem integral_Ioi_one_log_div (φ : ℝ → ℝ) :
    ∫ X in Ioi (1:ℝ), φ (log X) / X = ∫ u in Ioi (0:ℝ), φ u := by
  have himg : exp '' Ioi (0:ℝ) = Ioi 1 := by
    ext X; constructor
    · rintro ⟨u, hu, rfl⟩; exact one_lt_exp_iff.mpr hu
    · intro hX
      have hX0 : (0:ℝ) < X := lt_trans one_pos hX
      refine ⟨log X, log_pos hX, exp_log hX0⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f := exp) (f' := exp)
    (s := Ioi (0:ℝ)) measurableSet_Ioi
    (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn
    (fun X => φ (log X) / X)
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [smul_eq_mul, log_exp, abs_of_pos (exp_pos u)]
  field_simp

/-- version with the weight X^{-α-1}(log X)^ν written via u: X^{-α} = e^{-α u}. -/
theorem integral_Ioi_one_weight (ψ : ℝ → ℝ) (α : ℝ) :
    ∫ X in Ioi (1:ℝ), ψ (log X) * X ^ (-α - 1) = ∫ u in Ioi (0:ℝ), ψ u * exp (-(α*u)) := by
  have := integral_Ioi_one_log_div (fun u => ψ u * exp (-(α*u)))
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun X hX => ?_)
  have hX0 : (0:ℝ) < X := lt_trans one_pos hX
  rw [rpow_sub hX0, rpow_one, rpow_neg hX0.le, rpow_def_of_pos hX0]
  rw [show -(α * log X) = -(log X * α) by ring, exp_neg]
  ring

#print axioms integral_Ioi_one_log_div
#print axioms integral_Ioi_one_weight
