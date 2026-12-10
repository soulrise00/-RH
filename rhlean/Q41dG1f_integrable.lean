import Mathlib
open Real MeasureTheory Set

/-- Q41d-G1f(a): integrability in u-space. measurable g, |g u| ≤ M e^u on (0,∞), α>1 ⇒
  u ↦ g u · u^ν · e^{-αu} integrable on (0,∞). -/
theorem integrable_dominated (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α : ℝ) (hα : 1 < α)
    (hgM : ∀ u, 0 < u → |g u| ≤ M * exp u) :
    IntegrableOn (fun u => g u * u^(ν:ℝ) * exp (-(α*u))) (Ioi 0) := by
  have hc : 0 < α - 1 := by linarith
  have hI0 : IntegrableOn (fun u : ℝ => exp (-((α-1)*u)) * u^(ν:ℝ)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (ν:ℝ)) (b := α-1)
      (by have : (0:ℝ) ≤ ν := Nat.cast_nonneg ν; linarith) (by norm_num) hc
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have hmeas : AEStronglyMeasurable (fun u => g u * u^(ν:ℝ) * exp (-(α*u))) (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    exact (hg.mul (measurable_id.pow_const _)).mul (measurable_exp.comp (measurable_id.const_mul α).neg)
  refine Integrable.mono' (hI0.const_mul M) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun u hu => ?_))
  have hu0 : (0:ℝ) < u := hu
  have hp : 0 ≤ u^(ν:ℝ) * exp (-(α*u)) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ u^(ν:ℝ)),
    abs_of_pos (exp_pos _)]
  calc |g u| * u^(ν:ℝ) * exp (-(α*u)) = |g u| * (u^(ν:ℝ) * exp (-(α*u))) := by ring
    _ ≤ (M * exp u) * (u^(ν:ℝ) * exp (-(α*u))) := mul_le_mul_of_nonneg_right (hgM u hu0) hp
    _ = M * (exp (-((α-1)*u)) * u^(ν:ℝ)) := by
        rw [show -((α-1)*u) = u + -(α*u) by ring, exp_add]; ring

/-- Q41d-G1f(b): the step-(3) identity  -∫_I g w = -∫_{(0,∞)} g w + ∫_{(0,∞)\I} g w. -/
theorem neg_inner_eq (f : ℝ → ℝ) (I : Set ℝ) (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0)
    (hf : IntegrableOn f (Ioi 0)) :
    -(∫ u in I, f u) = -(∫ u in Ioi 0, f u) + ∫ u in Ioi 0 \ I, f u := by
  have hU : I ∪ (Ioi 0 \ I) = Ioi (0:ℝ) := union_diff_cancel hI0
  have h := setIntegral_union (μ := volume) (f := f) disjoint_sdiff_right
    (measurableSet_Ioi.diff hI) (hf.mono_set hI0) (hf.mono_set diff_subset)
  rw [hU] at h
  linarith

#print axioms integrable_dominated
#print axioms neg_inner_eq
