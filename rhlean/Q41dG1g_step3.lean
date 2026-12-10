import Mathlib
open Real MeasureTheory Set

lemma gamma_int (ν : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => exp (-(c*u)) * u^(ν:ℝ)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (ν:ℝ)) (b := c)
    (by have : (0:ℝ) ≤ ν := Nat.cast_nonneg ν; linarith) (by norm_num) hc
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]; ring_nf

/-- Q41d-G1g: step (3) of thm:Gint in u-space, abstract form.
  w(u)=u^ν e^{-αu}. If g measurable, |g| ≤ M e^u on (0,∞), g ≤ C e^{θu} on I ⊆ (0,∞), θ < α, 1 < α, then
  ∫_{(0,∞)} |g| w ≤ 2C ∫_{(0,∞)} e^{θu} w − ∫_{(0,∞)} g w + 2 ∫_{(0,∞)\I} |g| w. -/
theorem step3_abstract (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M C α θ : ℝ)
    (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (hgM : ∀ u, 0 < u → |g u| ≤ M * exp u)
    (I : Set ℝ) (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0)
    (hgI : ∀ u ∈ I, g u ≤ C * exp (θ*u)) :
    ∫ u in Ioi 0, |g u| * (u^(ν:ℝ) * exp (-(α*u)))
      ≤ 2*C * (∫ u in Ioi 0, exp (θ*u) * (u^(ν:ℝ) * exp (-(α*u))))
        - (∫ u in Ioi 0, g u * (u^(ν:ℝ) * exp (-(α*u))))
        + 2 * ∫ u in Ioi 0 \ I, |g u| * (u^(ν:ℝ) * exp (-(α*u))) := by
  set w : ℝ → ℝ := fun u => u^(ν:ℝ) * exp (-(α*u)) with hw
  have hO : MeasurableSet (Ioi (0:ℝ) \ I) := measurableSet_Ioi.diff hI
  -- integrability
  have hgw : IntegrableOn (fun u => g u * w u) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun u => g u * w u) (volume.restrict (Ioi 0)) := by
      apply Measurable.aestronglyMeasurable
      exact hg.mul ((measurable_id.pow_const _).mul (measurable_exp.comp (measurable_id.const_mul α).neg))
    refine Integrable.mono' ((gamma_int ν (by linarith : (0:ℝ) < α - 1)).const_mul M) hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun u hu => ?_))
    have hu0 : (0:ℝ) < u := hu
    have hp : 0 ≤ w u := by simp only [hw]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    calc |g u| * w u ≤ (M * exp u) * w u := mul_le_mul_of_nonneg_right (hgM u hu0) hp
      _ = M * (exp (-((α-1)*u)) * u^(ν:ℝ)) := by
          simp only [hw]; rw [show -((α-1)*u) = u + -(α*u) by ring, exp_add]; ring
  have hagw : IntegrableOn (fun u => |g u| * w u) (Ioi 0) := by
    have hn : IntegrableOn (fun u => ‖g u * w u‖) (Ioi 0) := hgw.norm
    refine IntegrableOn.congr_fun hn (fun u hu => ?_) measurableSet_Ioi
    have hp : 0 ≤ w u := by simp only [hw]; have : (0:ℝ) < u := hu; positivity
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have hew : IntegrableOn (fun u => exp (θ*u) * w u) (Ioi 0) := by
    refine (gamma_int ν (by linarith : (0:ℝ) < α - θ)).congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [hw]; rw [show -((α-θ)*u) = θ*u + -(α*u) by ring, exp_add]; ring
  -- split |g|w and g w over I and O
  have hsplit : ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) →
      ∫ u in Ioi 0, f u = (∫ u in I, f u) + ∫ u in Ioi 0 \ I, f u := by
    intro f hf
    have h := setIntegral_union (μ := volume) (f := f) disjoint_sdiff_right hO
      (hf.mono_set hI0) (hf.mono_set sdiff_subset)
    rwa [union_sdiff_cancel hI0] at h
  have h1 := hsplit _ hagw
  have h2 := hsplit _ hgw
  -- inner: ∫_I |g| w ≤ ∫_I (2C e^{θu} w − g w)
  have hIn : ∫ u in I, |g u| * w u ≤ ∫ u in I, (2*C*(exp (θ*u) * w u) - g u * w u) := by
    refine setIntegral_mono_on (hagw.mono_set hI0)
      (((hew.mono_set hI0).const_mul (2*C)).sub (hgw.mono_set hI0)) hI (fun u hu => ?_)
    have hp : 0 ≤ w u := by simp only [hw]; have : (0:ℝ) < u := hI0 hu; positivity
    have hab : |g u| ≤ 2*C*exp (θ*u) - g u := by
      have := hgI u hu
      rcases abs_cases (g u) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [exp_pos (θ*u), mul_nonneg hC (exp_pos (θ*u)).le]
    nlinarith
  rw [integral_sub ((hew.mono_set hI0).const_mul (2*C)) (hgw.mono_set hI0), integral_const_mul] at hIn
  -- ∫_I e^{θ}w ≤ ∫_{(0,∞)} e^{θ}w (nonneg integrand) needs C ≥ 0; avoid: keep exact split
  have h3 := hsplit _ hew
  -- ∫_O g w ≤ ∫_O |g| w
  have hOg : ∫ u in Ioi 0 \ I, g u * w u ≤ ∫ u in Ioi 0 \ I, |g u| * w u := by
    refine setIntegral_mono_on (hgw.mono_set sdiff_subset) (hagw.mono_set sdiff_subset) hO (fun u hu => ?_)
    have hp : 0 ≤ w u := by simp only [hw]; have : (0:ℝ) < u := hu.1; positivity
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hp
  have hOe : 0 ≤ ∫ u in Ioi 0 \ I, exp (θ*u) * w u := by
    refine setIntegral_nonneg hO (fun u hu => ?_)
    have : (0:ℝ) < u := hu.1; simp only [hw]; positivity
  have hCO := mul_nonneg hC hOe
  have h4 : 2*C*(∫ u in Ioi 0, exp (θ*u) * w u)
      = 2*C*(∫ u in I, exp (θ*u) * w u) + 2*C*(∫ u in Ioi 0 \ I, exp (θ*u) * w u) := by
    rw [h3]; ring
  linarith

#print axioms step3_abstract
