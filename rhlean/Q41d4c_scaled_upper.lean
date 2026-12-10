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

/-- Q41a (upper tail): for n>0, b≥1: ∫_{[bn,∞)} e^{-t} t^{n-1} dt ≤ Γ(n) (b e^{1-b})^n. -/
theorem gamma_upper_tail (n b : ℝ) (hn : 0 < n) (hb : 1 ≤ b) :
    ∫ t in Ici (b*n), exp (-t) * t^(n-1)
      ≤ Gamma n * (b * exp (1 - b))^n := by
  have hb0 : 0 < b := by linarith
  set r : ℝ := 1 / b with hr
  have hr0 : 0 < r := by positivity
  have hlam : 0 ≤ 1 - r := by
    rw [hr, sub_nonneg, div_le_iff₀ hb0]; linarith
  have hbn : 0 < b*n := mul_pos hb0 hn
  have hG : IntegrableOn (fun t : ℝ => exp (-t) * t^(n-1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hn
  have hsub : Ici (b*n) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hbn ht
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
  calc ∫ t in Ici (b*n), exp (-t) * t^(n-1)
      ≤ ∫ t in Ici (b*n), exp (-((1-r)*(b*n))) * (t^(n-1) * exp (-(r*t))) := by
        apply setIntegral_mono_on
        · exact hG.mono_set hsub
        · exact (hint.mono_set hsub).const_mul _
        · exact measurableSet_Ici
        · intro t ht
          have ht0 : 0 ≤ t^(n-1) := rpow_nonneg (le_of_lt (hsub ht)) _
          rw [← mul_assoc, mul_comm (exp (-((1-r)*(b*n)))) (t^(n-1)), mul_assoc, ← exp_add,
            mul_comm (exp (-t))]
          apply mul_le_mul_of_nonneg_left _ ht0
          apply exp_le_exp.mpr
          have : b*n ≤ t := ht
          nlinarith [this, hlam]
    _ ≤ ∫ t in Ioi 0, exp (-((1-r)*(b*n))) * (t^(n-1) * exp (-(r*t))) := by
        apply setIntegral_mono_set (hint.const_mul _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
        · exact Filter.Eventually.of_forall (fun t ht => hsub ht)
    _ = exp (-((1-r)*(b*n))) * ((1/r)^n * Gamma n) := by
        rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hn hr0]
    _ = Gamma n * (b * exp (1 - b))^n := by
        have : -((1-r)*(b*n)) = (1-b)*n := by rw [hr]; field_simp; ring
        rw [this, hr, one_div_one_div, mul_rpow hb0.le (exp_pos _).le, ← Real.exp_mul]
        ring



/-- Q41d-4c: scaled Gamma upper tail.  For c>0, B>0 with cB ≥ n,
  ∫_{(B,∞)} e^{-cu} u^{n-1} du ≤ c^{-n} Γ(n) (b e^{1-b})^n,  b = cB/n. -/
theorem scaled_upper_tail (n c B : ℝ) (hn : 0 < n) (hc : 0 < c) (hB : 0 < B) (hge : n ≤ c * B) :
    ∫ u in Ioi B, exp (-(c*u)) * u^(n-1)
      ≤ c^(-n) * (Gamma n * ((c*B/n) * exp (1 - c*B/n))^n) := by
  have hb1 : 1 ≤ c*B/n := by rw [le_div_iff₀ hn]; linarith
  have hT := gamma_upper_tail n (c*B/n) hn hb1
  have hbn : c*B/n*n = c*B := by field_simp
  rw [hbn, integral_Ici_eq_integral_Ioi] at hT
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi (fun t => exp (-t) * t^(n-1)) B hc
  have h2 : (∫ u in Ioi B, exp (-(c*u)) * (c*u)^(n-1))
      = c^(n-1) * ∫ u in Ioi B, exp (-(c*u)) * u^(n-1) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt (lt_trans hB hu)
    simp only
    rw [Real.mul_rpow hc.le hu0]; ring
  rw [h2, smul_eq_mul] at h1
  have hcv : (∫ t in Ioi (c*B), exp (-t) * t^(n-1))
      = c^n * ∫ u in Ioi B, exp (-(c*u)) * u^(n-1) := by
    have : c^n = c * c^(n-1) := by
      rw [← Real.rpow_one_add' hc.le (by linarith : (1:ℝ) + (n-1) ≠ 0)]; ring_nf
    rw [this, mul_assoc, h1]; field_simp
  rw [hcv] at hT
  have hcn : 0 < c^n := Real.rpow_pos_of_pos hc n
  rw [Real.rpow_neg hc.le, ← div_eq_inv_mul, le_div_iff₀ hcn, mul_comm]
  exact hT

#print axioms scaled_upper_tail

