import Mathlib
open Real MeasureTheory Set


/-- pointwise: for c>0, u≥0, e^{-cu} u^k / k! ≤ c^{-k}. -/
theorem gamma_density_le (k : ℕ) {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    exp (-(c*u)) * u^k / (k.factorial : ℝ) ≤ (c^k)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp (c*u) (mul_nonneg hc.le hu) k
  have hck : 0 < c^k := pow_pos hc k
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [mul_pow, div_le_iff₀ hf] at h
  rw [div_le_iff₀ hf, ← div_eq_inv_mul, le_div_iff₀ hck, mul_comm _ (c^k)]
  have he : 0 < exp (-(c*u)) := exp_pos _
  have : exp (-(c*u)) * exp (c*u) = 1 := by rw [← exp_add]; simp
  calc c^k * (exp (-(c*u)) * u^k) = exp (-(c*u)) * (c^k * u^k) := by ring
    _ ≤ exp (-(c*u)) * (exp (c*u) * k.factorial) := mul_le_mul_of_nonneg_left h he.le
    _ = k.factorial := by rw [← mul_assoc, this, one_mul]
  

/-- Q41d-4g: exceptional-set part.  E ⊆ [0,∞) measurable, finite volume:
  ∫_E e^{-cu}u^k/k! du ≤ c^{-k} vol(E). -/
theorem exceptional_part (k : ℕ) {c : ℝ} (hc : 0 < c) (E : Set ℝ) (hE : MeasurableSet E)
    (hE0 : E ⊆ Ici 0) (hfin : volume E < ⊤) :
    ∫ u in E, exp (-(c*u)) * u^k / (k.factorial : ℝ) ≤ (c^k)⁻¹ * (volume E).toReal := by
  have hconst : ∫ u in E, (c^k)⁻¹ = (volume E).toReal * (c^k)⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  rw [mul_comm, ← hconst]
  apply setIntegral_mono_on _ (integrableOn_const (by exact hfin.ne)) hE
  · intro u hu; exact gamma_density_le k hc (hE0 hu)
  · -- integrability: bounded measurable function on finite-measure set
    refine Measure.integrableOn_of_bounded (M := (c^k)⁻¹) hfin.ne ?_ ?_
    · fun_prop
    · refine (ae_restrict_iff' hE).mpr (Filter.Eventually.of_forall fun u hu => ?_)
      have hnn : 0 ≤ exp (-(c*u)) * u^k / (k.factorial : ℝ) := by
        have := hE0 hu; simp only [mem_Ici] at this; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact gamma_density_le k hc (hE0 hu)

#print axioms exceptional_part

