import Mathlib
open Real MeasureTheory Set

/-- Q41a (lower tail): Chernoff bound for the Gamma integral. For n>0, 0<a≤1:
∫_{(0,an]} e^{-t} t^{n-1} dt ≤ Γ(n) (a e^{1-a})^n. -/
theorem gamma_lower_tail (n a : ℝ) (hn : 0 < n) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ t in Ioc 0 (a*n), exp (-t) * t^(n-1)
      ≤ Gamma n * (a * exp (1 - a))^n := by
  set r : ℝ := 1 / a with hr
  have hr0 : 0 < r := by positivity
  have hlam : 0 ≤ r - 1 := by rw [hr, sub_nonneg, le_div_iff₀ ha]; linarith
  have hG : IntegrableOn (fun t : ℝ => exp (-t) * t^(n-1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hn
  have hint : IntegrableOn (fun t : ℝ => t^(n-1) * exp (-(r*t))) (Ioi 0) := by
    have h2 : IntegrableOn (fun t : ℝ => exp (-(r*t)) * (r*t)^(n-1)) (Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => exp (-t) * t^(n-1)) 0 hr0).mpr
        (by simpa using hG)
      simpa using this
    have h3 : IntegrableOn (fun t : ℝ => (r^(n-1))⁻¹ * (exp (-(r*t)) * (r*t)^(n-1))) (Ioi 0) :=
      h2.const_mul _
    refine h3.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht
    have hrn : 0 < r^(n-1) := rpow_pos_of_pos hr0 _
    simp only
    rw [mul_rpow hr0.le ht0]; field_simp
  calc ∫ t in Ioc 0 (a*n), exp (-t) * t^(n-1)
      ≤ ∫ t in Ioc 0 (a*n), exp ((r-1)*(a*n)) * (t^(n-1) * exp (-(r*t))) := by
        apply setIntegral_mono_on
        · exact hG.mono_set Ioc_subset_Ioi_self
        · exact (hint.mono_set Ioc_subset_Ioi_self).const_mul _
        · exact measurableSet_Ioc
        · intro t ht
          have ht0 : 0 ≤ t^(n-1) := rpow_nonneg (le_of_lt ht.1) _
          rw [← mul_assoc, mul_comm (exp ((r-1)*(a*n))) (t^(n-1)), mul_assoc, ← exp_add,
            mul_comm (exp (-t))]
          apply mul_le_mul_of_nonneg_left _ ht0
          apply exp_le_exp.mpr
          nlinarith [ht.2, hlam]
    _ ≤ ∫ t in Ioi 0, exp ((r-1)*(a*n)) * (t^(n-1) * exp (-(r*t))) := by
        apply setIntegral_mono_set (hint.const_mul _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
        · exact Filter.Eventually.of_forall (fun t ht => Ioc_subset_Ioi_self ht)
    _ = exp ((r-1)*(a*n)) * ((1/r)^n * Gamma n) := by
        rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hn hr0]
    _ = Gamma n * (a * exp (1 - a))^n := by
        have : (r-1)*(a*n) = (1-a)*n := by rw [hr]; field_simp
        rw [this, hr, one_div_one_div, mul_rpow ha.le (exp_pos _).le, ← Real.exp_mul]
        ring


/-- Q41d-4b: scaled Gamma lower tail.  For c>0, 0<A with cA ≤ n,
  ∫_{(0,A]} e^{-cu} u^{n-1} du ≤ c^{-n} Γ(n) (a e^{1-a})^n,  a = cA/n. -/
theorem scaled_lower_tail (n c A : ℝ) (hn : 0 < n) (hc : 0 < c) (hA : 0 < A) (hle : c * A ≤ n) :
    ∫ u in Ioc 0 A, exp (-(c*u)) * u^(n-1)
      ≤ c^(-n) * (Gamma n * ((c*A/n) * exp (1 - c*A/n))^n) := by
  have ha : 0 < c*A/n := by positivity
  have ha1 : c*A/n ≤ 1 := by rw [div_le_one hn]; exact hle
  have hT := gamma_lower_tail n (c*A/n) hn ha ha1
  have han : c*A/n*n = c*A := by field_simp
  rw [han] at hT
  -- change of variables
  have hcv : (∫ t in (0:ℝ)..(c*A), exp (-t) * t^(n-1))
      = c^n * ∫ u in (0:ℝ)..A, exp (-(c*u)) * u^(n-1) := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := A)
      (fun t => exp (-t) * t^(n-1)) (ne_of_gt hc)
    simp only [mul_zero] at h1
    have h2 : (∫ u in (0:ℝ)..A, exp (-(c*u)) * (c*u)^(n-1))
        = c^(n-1) * ∫ u in (0:ℝ)..A, exp (-(c*u)) * u^(n-1) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hA.le] at hu
      simp only
      rw [Real.mul_rpow hc.le hu.1]; ring
    rw [h2, smul_eq_mul] at h1
    have : c^n = c * c^(n-1) := by
      rw [← Real.rpow_one_add' hc.le (by linarith : (1:ℝ) + (n-1) ≠ 0)]; ring_nf
    rw [this, mul_assoc, h1]; field_simp
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le hA.le] at hcv
  rw [hcv] at hT
  have hcn : 0 < c^n := Real.rpow_pos_of_pos hc n
  rw [Real.rpow_neg hc.le]
  rw [← div_eq_inv_mul, le_div_iff₀ hcn, mul_comm]
  exact hT

#print axioms scaled_lower_tail

