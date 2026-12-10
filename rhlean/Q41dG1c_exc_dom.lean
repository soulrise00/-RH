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




/-- Q41d-G1c: E-part.  0≤g≤M e^u on (0,∞), α>1, S⊆(0,∞) measurable with finite volume:
  ∫_S g(u) u^ν e^{-αu}/ν! ≤ M (α-1)^{-ν} vol(S). -/
theorem exceptional_dominated (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α : ℝ) (hα : 1 < α)
    (hM : 0 ≤ M) (hg0 : ∀ u, 0 < u → 0 ≤ g u) (hgM : ∀ u, 0 < u → g u ≤ M * exp u)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (hfin : volume S < ⊤) :
    ∫ u in S, g u * u^(ν:ℝ) * exp (-(α*u)) / (ν.factorial : ℝ)
      ≤ M * ((α-1)^ν)⁻¹ * (volume S).toReal := by
  have hc : 0 < α - 1 := by linarith
  have hf : (0:ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  have hpt : ∀ u ∈ S, g u * u^(ν:ℝ) * exp (-(α*u)) / (ν.factorial : ℝ) ≤ M * ((α-1)^ν)⁻¹ := by
    intro u hu
    have hu0 : 0 < u := hS0 hu
    have hd := gamma_density_le ν hc hu0.le
    rw [Real.rpow_natCast]
    have hp : 0 ≤ u^ν * exp (-(α*u)) / (ν.factorial:ℝ) := by positivity
    calc g u * u^ν * exp (-(α*u)) / (ν.factorial : ℝ) = g u * (u^ν * exp (-(α*u)) / (ν.factorial:ℝ)) := by ring
      _ ≤ (M * exp u) * (u^ν * exp (-(α*u)) / (ν.factorial:ℝ)) := mul_le_mul_of_nonneg_right (hgM u hu0) hp
      _ = M * (exp (-((α-1)*u)) * u^ν / (ν.factorial:ℝ)) := by
          rw [show -((α-1)*u) = u + -(α*u) by ring, exp_add]; ring
      _ ≤ M * ((α-1)^ν)⁻¹ := mul_le_mul_of_nonneg_left hd hM
  have hconst : ∫ u in S, M * ((α-1)^ν)⁻¹ = (volume S).toReal * (M * ((α-1)^ν)⁻¹) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hmeas : AEStronglyMeasurable (fun u => g u * u^(ν:ℝ) * exp (-(α*u)) / (ν.factorial : ℝ))
      (volume.restrict S) := by
    apply Measurable.aestronglyMeasurable
    exact ((hg.mul (measurable_id.pow_const _)).mul
      (measurable_exp.comp (measurable_id.const_mul α).neg)).div_const _
  have hC : IntegrableOn (fun _ : ℝ => M * ((α-1)^ν)⁻¹) S := integrableOn_const (by exact hfin.ne)
  have hL : IntegrableOn (fun u => g u * u^(ν:ℝ) * exp (-(α*u)) / (ν.factorial : ℝ)) S := by
    refine Integrable.mono' hC hmeas ?_
    refine (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall (fun u hu => ?_))
    have hu0 : 0 < u := hS0 hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hg0 u hu0; positivity)]
    exact hpt u hu
  calc _ ≤ ∫ u in S, M * ((α-1)^ν)⁻¹ := setIntegral_mono_on hL hC hS hpt
    _ = _ := by rw [hconst]; ring

#print axioms exceptional_dominated
