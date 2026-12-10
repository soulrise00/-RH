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


/-- Q41d-G1f(a): integrability in u-space. measurable g, |g u| ≤ M e^u on (0,∞), α>1 ⇒
  u ↦ g u · u^ν · e^{-αu} integrable on (0,∞). -/
theorem integrable_dominated_p (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α : ℝ) (hα : 1 < α)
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
theorem neg_inner_eq_p (f : ℝ → ℝ) (I : Set ℝ) (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0)
    (hf : IntegrableOn f (Ioi 0)) :
    -(∫ u in I, f u) = -(∫ u in Ioi 0, f u) + ∫ u in Ioi 0 \ I, f u := by
  have hU : I ∪ (Ioi 0 \ I) = Ioi (0:ℝ) := union_diff_cancel hI0
  have h := setIntegral_union (μ := volume) (f := f) disjoint_sdiff_right
    (measurableSet_Ioi.diff hI) (hf.mono_set hI0) (hf.mono_set diff_subset)
  rw [hU] at h
  linarith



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


/-- Q41d-4d: combined outer-part bound.  For n>0, c>0, 0<A, 0<B, cA ≤ n ≤ cB,
  with a=cA/n, b=cB/n and q ≥ max(a e^{1-a}, b e^{1-b}):
  ∫_{(0,A]} + ∫_{(B,∞)} e^{-cu}u^{n-1} ≤ 2 c^{-n} Γ(n) q^n. -/
theorem outer_part_bound (n c A B q : ℝ) (hn : 0 < n) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hle : c * A ≤ n) (hge : n ≤ c * B)
    (hqa : (c*A/n) * exp (1 - c*A/n) ≤ q) (hqb : (c*B/n) * exp (1 - c*B/n) ≤ q) :
    (∫ u in Ioc 0 A, exp (-(c*u)) * u^(n-1)) + (∫ u in Ioi B, exp (-(c*u)) * u^(n-1))
      ≤ 2 * c^(-n) * Gamma n * q^n := by
  have h1 := scaled_lower_tail n c A hn hc hA hle
  have h2 := scaled_upper_tail n c B hn hc hB hge
  have hpa : 0 ≤ (c*A/n) * exp (1 - c*A/n) := by positivity
  have hpb : 0 ≤ (c*B/n) * exp (1 - c*B/n) := by positivity
  have ea := Real.rpow_le_rpow hpa hqa hn.le
  have eb := Real.rpow_le_rpow hpb hqb hn.le
  have hcn : 0 ≤ c^(-n) := (Real.rpow_pos_of_pos hc _).le
  have hG : 0 ≤ Gamma n := (Real.Gamma_pos_of_pos hn).le
  have k : 0 ≤ c^(-n) * Gamma n := mul_nonneg hcn hG
  have ea' := mul_le_mul_of_nonneg_left ea k
  have eb' := mul_le_mul_of_nonneg_left eb k
  nlinarith [h1, h2, ea', eb']

/-- Integer form: n = ν+1, Γ(ν+1) = ν!. -/
theorem outer_part_bound_nat (ν : ℕ) (c A B q : ℝ) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hle : c * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ c * B)
    (hqa : (c*A/((ν:ℝ)+1)) * exp (1 - c*A/((ν:ℝ)+1)) ≤ q)
    (hqb : (c*B/((ν:ℝ)+1)) * exp (1 - c*B/((ν:ℝ)+1)) ≤ q) :
    ((∫ u in Ioc 0 A, exp (-(c*u)) * u^(ν:ℝ)) + (∫ u in Ioi B, exp (-(c*u)) * u^(ν:ℝ))) / (ν.factorial : ℝ)
      ≤ 2 * c^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1) := by
  have hn : (0:ℝ) < (ν:ℝ)+1 := by positivity
  have h := outer_part_bound ((ν:ℝ)+1) c A B q hn hc hA hB hle hge hqa hqb
  simp only [add_sub_cancel_right] at h
  rw [Real.Gamma_nat_eq_factorial] at h
  have hf : (0:ℝ) < (ν.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ν
  rw [div_le_iff₀ hf]
  linarith




/-- Q41d-G1b: domination on a piece.  If 0 ≤ g ≤ M e^u on (0,∞), α>1, c=α−1, S ⊆ (0,∞) measurable:
  ∫_S g(u) u^ν e^{-αu} ≤ M ∫_S e^{-cu} u^ν. -/
theorem dominated_piece (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α : ℝ) (hα : 1 < α)
    (hg0 : ∀ u, 0 < u → 0 ≤ g u) (hgM : ∀ u, 0 < u → g u ≤ M * exp u)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) :
    ∫ u in S, g u * u^(ν:ℝ) * exp (-(α*u)) ≤ M * ∫ u in S, exp (-((α-1)*u)) * u^(ν:ℝ) := by
  have hc : 0 < α - 1 := by linarith
  have hI0 : IntegrableOn (fun u : ℝ => exp (-((α-1)*u)) * u^(ν:ℝ)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (ν:ℝ)) (b := α-1)
      (by have : (0:ℝ) ≤ ν := Nat.cast_nonneg ν; linarith) (by norm_num) hc
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have hI : IntegrableOn (fun u : ℝ => exp (-((α-1)*u)) * u^(ν:ℝ)) S := hI0.mono_set hS0
  have hpt : ∀ u ∈ S, g u * u^(ν:ℝ) * exp (-(α*u)) ≤ M * (exp (-((α-1)*u)) * u^(ν:ℝ)) := by
    intro u hu
    have hu0 : 0 < u := hS0 hu
    have hp : 0 ≤ u^(ν:ℝ) * exp (-(α*u)) := by positivity
    calc g u * u^(ν:ℝ) * exp (-(α*u)) = g u * (u^(ν:ℝ) * exp (-(α*u))) := by ring
      _ ≤ (M * exp u) * (u^(ν:ℝ) * exp (-(α*u))) := mul_le_mul_of_nonneg_right (hgM u hu0) hp
      _ = M * (exp (u + -(α*u)) * u^(ν:ℝ)) := by rw [exp_add]; ring
      _ = M * (exp (-((α-1)*u)) * u^(ν:ℝ)) := by congr 2; ring_nf
  have hmeas : AEStronglyMeasurable (fun u => g u * u^(ν:ℝ) * exp (-(α*u))) (volume.restrict S) := by
    apply Measurable.aestronglyMeasurable
    exact (hg.mul (measurable_id.pow_const _)).mul (measurable_exp.comp (measurable_id.const_mul α).neg)
  have hL : IntegrableOn (fun u => g u * u^(ν:ℝ) * exp (-(α*u))) S := by
    refine Integrable.mono' (hI.const_mul M) hmeas ?_
    refine (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall (fun u hu => ?_))
    have hu0 : 0 < u := hS0 hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hg0 u hu0; positivity)]
    exact hpt u hu
  rw [← integral_const_mul]
  exact setIntegral_mono_on hL (hI.const_mul M) hS hpt

/-- Q41d-G1b: O-part of thm:Gint step (3) for a function dominated by M e^u. -/
theorem outer_part_dominated (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α A B q : ℝ)
    (hα : 1 < α) (hM : 0 ≤ M) (hg0 : ∀ u, 0 < u → 0 ≤ g u) (hgM : ∀ u, 0 < u → g u ≤ M * exp u)
    (hA : 0 < A) (hB : 0 < B)
    (hle : (α-1) * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ (α-1) * B)
    (hqa : ((α-1)*A/((ν:ℝ)+1)) * exp (1 - (α-1)*A/((ν:ℝ)+1)) ≤ q)
    (hqb : ((α-1)*B/((ν:ℝ)+1)) * exp (1 - (α-1)*B/((ν:ℝ)+1)) ≤ q) :
    ((∫ u in Ioc 0 A, g u * u^(ν:ℝ) * exp (-(α*u))) + (∫ u in Ioi B, g u * u^(ν:ℝ) * exp (-(α*u))))
      / (ν.factorial : ℝ) ≤ M * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1)) := by
  have hc : 0 < α - 1 := by linarith
  have h1 := dominated_piece ν g hg M α hα hg0 hgM (Ioc 0 A) measurableSet_Ioc (fun u hu => hu.1)
  have h2 := dominated_piece ν g hg M α hα hg0 hgM (Ioi B) measurableSet_Ioi
    (fun u hu => lt_trans hB hu)
  have h3 := outer_part_bound_nat ν (α-1) A B q hc hA hB hle hge hqa hqb
  have hf : (0:ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  rw [div_le_iff₀ hf] at h3 ⊢
  calc _ ≤ M * (∫ u in Ioc 0 A, exp (-((α-1)*u)) * u^(ν:ℝ)) + M * (∫ u in Ioi B, exp (-((α-1)*u)) * u^(ν:ℝ)) :=
        add_le_add h1 h2
    _ = M * ((∫ u in Ioc 0 A, exp (-((α-1)*u)) * u^(ν:ℝ)) + (∫ u in Ioi B, exp (-((α-1)*u)) * u^(ν:ℝ))) := by ring
    _ ≤ M * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1) * (ν.factorial:ℝ)) := mul_le_mul_of_nonneg_left h3 hM
    _ = _ := by ring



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


/-- union bound for a function nonnegative on t. -/
lemma setIntegral_union_le_of_nonneg (f : ℝ → ℝ) (s t : Set ℝ) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hf0 : ∀ u ∈ t, 0 ≤ f u)
    (hfs : IntegrableOn f s) (hft : IntegrableOn f t) :
    ∫ u in s ∪ t, f u ≤ (∫ u in s, f u) + ∫ u in t, f u := by
  have h : ∫ u in s ∪ t, f u = (∫ u in s, f u) + (∫ u in t \ s, f u) := by
    rw [← union_diff_self]
    exact setIntegral_union disjoint_sdiff_right (ht.diff hs) hfs (hft.mono_set diff_subset)
  have h2 : ∫ u in t \ s, f u ≤ ∫ u in t, f u :=
    setIntegral_mono_set hft ((ae_restrict_iff' ht).mpr (Filter.Eventually.of_forall hf0))
      (Filter.Eventually.of_forall (fun u (hu : u ∈ t \ s) => hu.1))
  linarith

/-- Q41d-G1i(a): O-part split.  f ≥ 0 integrable on (0,∞), 0 < A, 0 < B, S ⊆ (0,∞) measurable,
  I = Ioc A B \ S:  ∫_{(0,∞)\I} f ≤ ∫_{(0,A]} f + ∫_{(B,∞)} f + ∫_S f. -/
theorem outer_split (f : ℝ → ℝ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (S : Set ℝ) (hS : MeasurableSet S)
    (hS0 : S ⊆ Ioi 0) (hf : IntegrableOn f (Ioi 0)) (hf0 : ∀ u, 0 < u → 0 ≤ f u) :
    ∫ u in Ioi 0 \ (Ioc A B \ S), f u
      ≤ (∫ u in Ioc 0 A, f u) + (∫ u in Ioi B, f u) + ∫ u in S, f u := by
  have hsub : Ioi 0 \ (Ioc A B \ S) ⊆ (Ioc 0 A ∪ Ioi B) ∪ S := by
    intro u ⟨hu0, hu⟩
    by_cases h1 : u ≤ A
    · exact Or.inl (Or.inl ⟨hu0, h1⟩)
    · by_cases h2 : u ≤ B
      · by_contra hc
        exact hu ⟨⟨lt_of_not_ge h1, h2⟩, fun hs => hc (Or.inr hs)⟩
      · exact Or.inl (Or.inr (lt_of_not_ge h2))
  have hP : Ioc 0 A ⊆ Ioi (0:ℝ) := fun u hu => hu.1
  have hQ : Ioi B ⊆ Ioi (0:ℝ) := fun u hu => lt_trans hB hu
  have hPQ : Ioc 0 A ∪ Ioi B ⊆ Ioi (0:ℝ) := union_subset hP hQ
  have hU0 : (Ioc 0 A ∪ Ioi B) ∪ S ⊆ Ioi (0:ℝ) := union_subset hPQ hS0
  have hmeasO : MeasurableSet (Ioi (0:ℝ) \ (Ioc A B \ S)) :=
    measurableSet_Ioi.diff (measurableSet_Ioc.diff hS)
  have hmeasPQ : MeasurableSet (Ioc 0 A ∪ Ioi B) := measurableSet_Ioc.union measurableSet_Ioi
  have h1 : ∫ u in Ioi 0 \ (Ioc A B \ S), f u ≤ ∫ u in (Ioc 0 A ∪ Ioi B) ∪ S, f u :=
    setIntegral_mono_set (hf.mono_set hU0)
      ((ae_restrict_iff' (hmeasPQ.union hS)).mpr (Filter.Eventually.of_forall (fun u hu => hf0 u (hU0 hu))))
      (Filter.Eventually.of_forall hsub)
  have h2 := setIntegral_union_le_of_nonneg f _ S hmeasPQ hS (fun u hu => hf0 u (hS0 hu))
    (hf.mono_set hPQ) (hf.mono_set hS0)
  have h3 := setIntegral_union_le_of_nonneg f (Ioc 0 A) (Ioi B) measurableSet_Ioc measurableSet_Ioi
    (fun u hu => hf0 u (hQ hu)) (hf.mono_set hP) (hf.mono_set hQ)
  linarith

open ArithmeticFunction Finset Real Set Filter Asymptotics Topology MeasureTheory

noncomputable def vk (u : ℝ) : ℝ := max 0 (min (2 * u - 1) (2 - u))
noncomputable def Bfun (x : ℝ) : ℝ := (∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) - 3/4 * x

lemma vk_nonneg (u : ℝ) : 0 ≤ vk u := le_max_left _ _
lemma vk_le_one (u : ℝ) : vk u ≤ 1 := by
  unfold vk; apply max_le (by norm_num)
  rcases le_total u 1 with h | h
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)
lemma vk_zero_of_ge (u : ℝ) (hu : 2 ≤ u) : vk u = 0 := by
  unfold vk; apply le_antisymm _ (le_max_left _ _)
  apply max_le le_rfl; exact le_trans (min_le_right _ _) (by linarith)

/-- Q41d-5a: |Bfun x| ≤ (3(log 4 + 4) + 1) x for x ≥ 1. -/
theorem Bfun_abs_le (x : ℝ) (hx : 1 ≤ x) : |Bfun x| ≤ (3 * (Real.log 4 + 4) + 1) * x := by
  have hx0 : 0 < x := by linarith
  set N : ℕ := ⌊2 * x⌋₊ + 1 with hN
  have hzero : ∀ n ∉ range N, Λ n * vk ((n:ℝ) / x) = 0 := by
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have h2 : 2 * x ≤ n := by
      have := Nat.lt_floor_add_one (2 * x)
      have : (⌊2 * x⌋₊ + 1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [vk_zero_of_ge _ (by rw [le_div_iff₀ hx0]; linarith), mul_zero]
  have htsum : (∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) = ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x) :=
    tsum_eq_sum hzero
  have hS0 : 0 ≤ ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x) :=
    sum_nonneg fun n _ => mul_nonneg vonMangoldt_nonneg (vk_nonneg _)
  have hS1 : ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x) ≤ ∑ n ∈ range N, Λ n :=
    sum_le_sum fun n _ => by
      have := vk_le_one ((n:ℝ) / x); have := (vonMangoldt_nonneg (n := n))
      nlinarith
  have hS2 := Chebyshev.sum_range_vonMangoldt_le N
  have hNx : (N : ℝ) ≤ 3 * x := by
    rw [hN]; push_cast
    have := Nat.floor_le (show (0:ℝ) ≤ 2 * x by linarith)
    linarith
  have hl : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  have hS3 : ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x) ≤ (Real.log 4 + 4) * (3 * x) :=
    le_trans hS1 (le_trans hS2 (mul_le_mul_of_nonneg_left hNx hl))
  unfold Bfun; rw [htsum, abs_le]
  constructor <;> nlinarith

/-- predicate: f decays like t^{-a'} for every a' < a. -/
def DecayBelow (f : ℝ → ℂ) (a : ℝ) : Prop := ∀ a' < a, f =O[atTop] (fun t : ℝ => t ^ (-a'))

lemma decay_log_smul {f : ℝ → ℂ} {a : ℝ} (hf : DecayBelow f a) :
    DecayBelow (fun t => (Real.log t : ℂ) • f t) a := by
  intro a' ha'
  set a'' := (a + a') / 2
  have h1 := hf a'' (by simp only [a'']; linarith)
  have hε : 0 < a'' - a' := by simp only [a'']; linarith
  have h2 : (fun t : ℝ => (Real.log t : ℂ)) =O[atTop] (fun t : ℝ => t ^ (a'' - a')) := by
    have := (isLittleO_log_rpow_atTop hε).isBigO
    refine (IsBigO.of_norm_left ?_ )
    simpa [Complex.norm_real, Real.norm_eq_abs] using this.norm_left
  have h3 := h2.smul h1
  refine h3.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [smul_eq_mul, ← Real.rpow_add ht]
  simp only [one_mul]
  apply le_of_eq; congr 2; ring

lemma ev_zero_log_smul {f : ℝ → ℂ} (h : f =ᶠ[𝓝[>] 0] 0) :
    (fun t => (Real.log t : ℂ) • f t) =ᶠ[𝓝[>] 0] 0 := by
  filter_upwards [h] with t ht; simp [ht]

lemma bigO_of_ev_zero {f : ℝ → ℂ} (h : f =ᶠ[𝓝[>] 0] 0) (b : ℝ) :
    f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) :=
  h.trans_isBigO (isBigO_zero _ _)

/-- one step: derivative of the Mellin transform. -/
lemma mellin_step {f : ℝ → ℂ} {a : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf : DecayBelow f a) (h0 : f =ᶠ[𝓝[>] 0] 0) {w : ℂ} (hw : w.re < a) :
    HasDerivAt (mellin f) (mellin (fun t => (Real.log t : ℂ) • f t) w) w := by
  have h1 : (w.re + a) / 2 < a := by linarith
  have h2 : w.re < (w.re + a) / 2 := by linarith
  have h3 : w.re - 1 < w.re := by linarith
  have := mellin_hasDerivAt_of_isBigO_rpow (s := w) (a := (w.re + a) / 2) (b := w.re - 1) hfc
    (hf _ h1) h2 (bigO_of_ev_zero h0 _) h3
  simpa [Complex.real_smul] using this.2

lemma locInt_log_smul {f : ℝ → ℂ} (hfc : LocallyIntegrableOn f (Ioi 0)) :
    LocallyIntegrableOn (fun t => (Real.log t : ℂ) • f t) (Ioi 0) := by
  apply hfc.continuousOn_smul isOpen_Ioi.isLocallyClosed
  exact (Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono (fun t (ht : (0:ℝ) < t) => ne_of_gt ht)))

lemma locInt_pow {f : ℝ → ℂ} (hfc : LocallyIntegrableOn f (Ioi 0)) (k : ℕ) :
    LocallyIntegrableOn (fun t => (Real.log t : ℂ)^k • f t) (Ioi 0) := by
  induction k with
  | zero => simpa using hfc
  | succ j ihj =>
    have e : (fun t => (Real.log t : ℂ)^(j+1) • f t)
        = (fun t => (Real.log t : ℂ) • ((Real.log t : ℂ)^j • f t)) := by
      ext t; simp [pow_succ, smul_eq_mul]; ring
    rw [e]; exact locInt_log_smul ihj

lemma decay_pow {f : ℝ → ℂ} {a : ℝ} (hf : DecayBelow f a) (k : ℕ) :
    DecayBelow (fun t => (Real.log t : ℂ)^k • f t) a := by
  induction k with
  | zero => simpa using hf
  | succ j ihj =>
    intro a' ha'
    refine (decay_log_smul ihj a' ha').congr_left (fun t => ?_)
    simp [pow_succ, smul_eq_mul]; ring

/-- Q41d-5b: iterated derivative of a Mellin transform, f vanishing near 0, decaying below t^{-a}. -/
theorem mellin_iteratedDeriv {f : ℝ → ℂ} {a : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf : DecayBelow f a) (h0 : f =ᶠ[𝓝[>] 0] 0) (k : ℕ) :
    ∀ w : ℂ, w.re < a →
      iteratedDeriv k (mellin f) w = mellin (fun t => (Real.log t : ℂ)^k • f t) w := by
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    -- data for the k-th function
    set g : ℝ → ℂ := fun t => (Real.log t : ℂ)^k • f t with hg
    have gc : LocallyIntegrableOn g (Ioi 0) := locInt_pow hfc k
    have gd : DecayBelow g a := decay_pow hf k
    have g0 : g =ᶠ[𝓝[>] 0] 0 := by
      filter_upwards [h0] with t ht; simp [hg, ht]
    have hd := mellin_step gc gd g0 hw
    have hopen : IsOpen {z : ℂ | z.re < a} := isOpen_lt Complex.continuous_re continuous_const
    have heq : iteratedDeriv k (mellin f) =ᶠ[𝓝 w] mellin g :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) (fun z hz => ih z hz)
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]
    congr 1; ext t; simp [hg, pow_succ, smul_eq_mul]; ring



lemma vk_zero_of_nonpos (u : ℝ) (hu : u ≤ 0) : vk u = 0 := by
  unfold vk; apply le_antisymm _ (le_max_left _ _)
  apply max_le le_rfl; exact le_trans (min_le_left _ _) (by linarith)

lemma vk_continuous : Continuous vk := by unfold vk; fun_prop

lemma Bterm_zero (x : ℝ) (n : ℕ) (hn : n ∉ range (⌊2 * |x|⌋₊ + 1)) :
    Λ n * vk ((n:ℝ) / x) = 0 := by
  simp only [Finset.mem_range, not_lt] at hn
  have h2 : 2 * |x| ≤ n := by
    have := Nat.lt_floor_add_one (2 * |x|)
    have : (⌊2 * |x|⌋₊ + 1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rcases lt_or_ge 0 x with hx | hx
  · rw [abs_of_pos hx] at h2
    rw [vk_zero_of_ge _ (by rw [le_div_iff₀ hx]; linarith), mul_zero]
  · rw [vk_zero_of_nonpos _ (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx), mul_zero]

lemma Bfun_measurable : Measurable Bfun := by
  have hsum : Measurable (fun x : ℝ => ∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) := by
    apply measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x))
    · intro N
      apply Finset.measurable_sum
      intro n _
      exact measurable_const.mul (vk_continuous.measurable.comp (measurable_const.div measurable_id))
    · rw [tendsto_pi_nhds]; intro x
      exact (summable_of_ne_finset_zero (Bterm_zero x)).hasSum.tendsto_sum_nat
  unfold Bfun
  exact hsum.sub (measurable_const.mul measurable_id)

/-- the function whose Mellin transform at -s is F(s) = ∫_1^∞ B(X) X^{-s-1} dX. -/
noncomputable def gB : ℝ → ℂ := (Ioi (1:ℝ)).indicator (fun x => (Bfun x : ℂ))

lemma gB_norm_le (x : ℝ) : ‖gB x‖ ≤ ‖((3 * (Real.log 4 + 4) + 1) * x : ℝ)‖ := by
  unfold gB
  by_cases hx : x ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : (1:ℝ) ≤ x := le_of_lt hx
    refine le_trans (Bfun_abs_le x h1) (le_abs_self _)
  · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

lemma gB_locInt : LocallyIntegrableOn gB (Ioi 0) := by
  have hc : LocallyIntegrable (fun x : ℝ => ((3 * (Real.log 4 + 4) + 1) * x : ℝ)) volume :=
    (continuous_const.mul continuous_id).locallyIntegrable
  have hm : AEStronglyMeasurable gB volume := by
    unfold gB
    exact ((Complex.measurable_ofReal.comp Bfun_measurable).indicator measurableSet_Ioi).aestronglyMeasurable
  exact (hc.mono hm (Filter.Eventually.of_forall gB_norm_le)).locallyIntegrableOn _

lemma gB_decay : DecayBelow gB (-1) := by
  intro a' ha'
  refine IsBigO.of_bound (3 * (Real.log 4 + 4) + 1) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hC : 0 ≤ 3 * (Real.log 4 + 4) + 1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  refine le_trans (gB_norm_le t) ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  apply mul_le_mul_of_nonneg_left _ hC
  calc t = t ^ (1:ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ (-a') := Real.rpow_le_rpow_of_exponent_le ht (by linarith)

lemma gB_zero_near0 : gB =ᶠ[𝓝[>] 0] 0 := by
  have : Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [this] with t ht
  unfold gB; rw [indicator_of_notMem (by simp only [Set.mem_Ioi, not_lt]; exact le_of_lt ht)]; rfl

/-- Q41d-5c: for Re w < -1, the k-th derivative of the Mellin transform of 1_{(1,∞)}B is
  the Mellin transform of (log t)^k 1_{(1,∞)}B. -/
theorem gB_mellin_iteratedDeriv (k : ℕ) (w : ℂ) (hw : w.re < -1) :
    iteratedDeriv k (mellin gB) w = mellin (fun t => (Real.log t : ℂ)^k • gB t) w :=
  mellin_iteratedDeriv gB_locInt gB_decay gB_zero_near0 k w hw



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



/-- Q41d-G1h(a): the I-weight integral. ∫_{(0,∞)} e^{θu} u^ν e^{-αu} du = Γ(ν+1)/(α-θ)^{ν+1}. -/
theorem weight_gamma (ν : ℕ) {α θ : ℝ} (hθα : θ < α) :
    ∫ u in Ioi (0:ℝ), exp (θ*u) * (u^(ν:ℝ) * exp (-(α*u)))
      = (1/(α-θ))^((ν:ℝ)+1) * Real.Gamma ((ν:ℝ)+1) := by
  have hc : 0 < α - θ := by linarith
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (ν:ℝ)+1) (r := α-θ) (by positivity) hc
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [add_sub_cancel_right]
  rw [show -((α-θ)*u) = θ*u + -(α*u) by ring, exp_add]; ring

/-- Q41d-G1h(b): step (3) for the actual B, in u = log X. -/
theorem step3_B (ν : ℕ) (C α θ : ℝ) (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (I : Set ℝ) (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0)
    (hBI : ∀ u ∈ I, Bfun (exp u) ≤ C * exp (θ*u)) :
    ∫ u in Ioi 0, |Bfun (exp u)| * (u^(ν:ℝ) * exp (-(α*u)))
      ≤ 2*C * ((1/(α-θ))^((ν:ℝ)+1) * Real.Gamma ((ν:ℝ)+1))
        - (∫ u in Ioi 0, Bfun (exp u) * (u^(ν:ℝ) * exp (-(α*u))))
        + 2 * ∫ u in Ioi 0 \ I, |Bfun (exp u)| * (u^(ν:ℝ) * exp (-(α*u))) := by
  have hg : Measurable (fun u => Bfun (exp u)) := Bfun_measurable.comp measurable_exp
  have hgM : ∀ u, 0 < u → |Bfun (exp u)| ≤ (3 * (Real.log 4 + 4) + 1) * exp u := fun u hu =>
    Bfun_abs_le (exp u) (by have := add_one_le_exp u; linarith)
  have h := step3_abstract ν (fun u => Bfun (exp u)) hg _ C α θ hα hθα hC hgM I hI hI0 hBI
  rw [weight_gamma ν hθα] at h
  exact h



/-- Q41d-G1i(b): step (3) of thm:Gint for the actual B, all pieces bounded (u = log X).
  M = 17.2 domination; A = log Y, B' = λ log Y, S = log E_Y, I = (A,B'] \ S. -/
theorem step3_B_full (ν : ℕ) (C α θ A B' q : ℝ) (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (hA : 0 < A) (hB : 0 < B')
    (hle : (α-1) * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ (α-1) * B')
    (hqa : ((α-1)*A/((ν:ℝ)+1)) * exp (1 - (α-1)*A/((ν:ℝ)+1)) ≤ q)
    (hqb : ((α-1)*B'/((ν:ℝ)+1)) * exp (1 - (α-1)*B'/((ν:ℝ)+1)) ≤ q)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (hfin : volume S < ⊤)
    (hBI : ∀ u ∈ Ioc A B' \ S, Bfun (exp u) ≤ C * exp (θ*u)) :
    (∫ u in Ioi 0, |Bfun (exp u)| * (u^(ν:ℝ) * exp (-(α*u)))) / (ν.factorial : ℝ)
      ≤ 2*C * (1/(α-θ))^((ν:ℝ)+1)
        - (∫ u in Ioi 0, Bfun (exp u) * (u^(ν:ℝ) * exp (-(α*u)))) / (ν.factorial : ℝ)
        + 2 * ((3 * (Real.log 4 + 4) + 1) * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1))
               + (3 * (Real.log 4 + 4) + 1) * ((α-1)^ν)⁻¹ * (volume S).toReal) := by
  set M : ℝ := 3 * (Real.log 4 + 4) + 1 with hMdef
  have hM : 0 ≤ M := by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); rw [hMdef]; linarith
  set g : ℝ → ℝ := fun u => |Bfun (exp u)| with hgdef
  have hgm : Measurable g := (Bfun_measurable.comp measurable_exp).abs
  have hg0 : ∀ u, 0 < u → 0 ≤ g u := fun u _ => abs_nonneg _
  have hgM : ∀ u, 0 < u → g u ≤ M * exp u := fun u hu =>
    Bfun_abs_le (exp u) (by have := add_one_le_exp u; linarith)
  have hI : MeasurableSet (Ioc A B' \ S) := measurableSet_Ioc.diff hS
  have hI0 : Ioc A B' \ S ⊆ Ioi 0 := fun u hu => lt_trans hA hu.1.1
  have h3 := step3_B ν C α θ hα hθα hC _ hI hI0 hBI
  -- integrability of f = g·w on (0,∞)
  have hfi : IntegrableOn (fun u => g u * (u^(ν:ℝ) * exp (-(α*u)))) (Ioi 0) := by
    have h := integrable_dominated_p ν g hgm M α hα (fun u hu => by rw [abs_of_nonneg (hg0 u hu)]; exact hgM u hu)
    refine h.congr_fun (fun u _ => by ring) measurableSet_Ioi
  have hsp := outer_split (fun u => g u * (u^(ν:ℝ) * exp (-(α*u)))) A B' hA hB S hS hS0 hfi
    (fun u hu => mul_nonneg (hg0 u hu) (by positivity))
  have hout := outer_part_dominated ν g hgm M α A B' q hα hM hg0 hgM hA hB hle hge hqa hqb
  have hexc := exceptional_dominated ν g hgm M α hα hM hg0 hgM S hS hS0 hfin
  have hf : (0:ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  have hGam : Real.Gamma ((ν:ℝ)+1) = ν.factorial := by exact_mod_cast Real.Gamma_nat_eq_factorial ν
  -- reassociate
  have ra : ∀ T : Set ℝ, ∫ u in T, g u * u^(ν:ℝ) * exp (-(α*u)) = ∫ u in T, g u * (u^(ν:ℝ) * exp (-(α*u))) :=
    fun T => by simp_rw [mul_assoc]
  rw [ra, ra] at hout
  rw [integral_div, ra] at hexc
  rw [div_le_iff₀ hf] at hout hexc
  rw [hGam] at h3
  rw [div_le_iff₀ hf]
  have e1 : (2*C*(1/(α-θ))^((ν:ℝ)+1) - (∫ u in Ioi 0, Bfun (exp u) * (u^(ν:ℝ) * exp (-(α*u)))) / (ν.factorial:ℝ)
      + 2*(M*(2*(α-1)^(-((ν:ℝ)+1))*q^((ν:ℝ)+1)) + M*((α-1)^ν)⁻¹*(volume S).toReal)) * (ν.factorial:ℝ)
      = 2*C*((1/(α-θ))^((ν:ℝ)+1) * (ν.factorial:ℝ)) - (∫ u in Ioi 0, Bfun (exp u) * (u^(ν:ℝ) * exp (-(α*u))))
        + 2*(M*(2*(α-1)^(-((ν:ℝ)+1))*q^((ν:ℝ)+1)) * (ν.factorial:ℝ) + M*((α-1)^ν)⁻¹*(volume S).toReal * (ν.factorial:ℝ)) := by
    field_simp
  rw [e1]
  linarith


/-- F(s) = ∫_1^∞ B(X) X^{-s-1} dX, as a function on ℂ. -/
noncomputable def FB (s : ℂ) : ℂ := mellin gB (-s)

/-- (i) FB agrees with the integral of Q3_Mellin_full (mellin_B's left side). -/
theorem FB_eq_integral (s : ℂ) :
    FB s = ∫ x in Ioi (1:ℝ), (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1) := by
  unfold FB mellin gB
  have : (fun t : ℝ => (t:ℂ) ^ (-s - 1) • (Ioi (1:ℝ)).indicator (fun x => (Bfun x : ℂ)) t)
      = (Ioi (1:ℝ)).indicator (fun t => (Bfun t : ℂ) * (t:ℂ) ^ (-s - 1)) := by
    ext t; by_cases ht : t ∈ Ioi (1:ℝ)
    · simp [indicator_of_mem ht, smul_eq_mul, mul_comm]
    · simp [indicator_of_notMem ht]
  rw [this, setIntegral_indicator measurableSet_Ioi]
  have hsub : Ioi (1:ℝ) ⊆ Ioi (0:ℝ) := fun t (ht : (1:ℝ) < t) => (show (0:ℝ) < t by linarith)
  rw [Set.inter_eq_right.mpr hsub]

/-- (ii) normalised derivatives: for Re s > 1,
  (-1)^ν F^{(ν)}(s) = mellin ((log t)^ν gB) (-s). -/
theorem FB_iteratedDeriv (ν : ℕ) (s : ℂ) (hs : 1 < s.re) :
    (-1 : ℂ)^ν * iteratedDeriv ν FB s = mellin (fun t => (Real.log t : ℂ)^ν • gB t) (-s) := by
  have h1 : iteratedDeriv ν FB s = (-1 : ℂ)^ν • iteratedDeriv ν (mellin gB) (-s) := by
    unfold FB; exact iteratedDeriv_comp_neg ν (mellin gB) s
  rw [h1, smul_eq_mul, ← mul_assoc, ← mul_pow]
  norm_num
  exact gB_mellin_iteratedDeriv ν (-s) (by simp; linarith)

/-- (iii) the bound |F_ν(s)| ≤ ∫ |B| w_ν(Re s), in un-normalised form. -/
theorem mellin_log_norm_le (ν : ℕ) (w : ℂ) :
    ‖mellin (fun t => (Real.log t : ℂ)^ν • gB t) w‖
      ≤ ∫ t in Ioi (0:ℝ), t ^ (w.re - 1) * (|Real.log t| ^ ν * ‖gB t‖) := by
  unfold mellin
  refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp



/-- Q41d-G1j(a): for Re s = α > 1,  ‖FB^{(ν)}(s)‖ ≤ ∫_{(0,∞)} |B(e^u)| u^ν e^{-αu} du. -/
theorem FB_deriv_norm_le (ν : ℕ) (s : ℂ) (hs : 1 < s.re) :
    ‖iteratedDeriv ν FB s‖
      ≤ ∫ u in Ioi (0:ℝ), |Bfun (Real.exp u)| * (u^(ν:ℝ) * Real.exp (-(s.re*u))) := by
  have h1 := FB_iteratedDeriv ν s hs
  have hn : ‖iteratedDeriv ν FB s‖ = ‖(-1 : ℂ)^ν * iteratedDeriv ν FB s‖ := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hn, h1]
  refine le_trans (mellin_log_norm_le ν (-s)) (le_of_eq ?_)
  simp only [Complex.neg_re]
  -- integrand vanishes on (0,1]; rewrite as indicator of Ioi 1
  have hind : ∀ t ∈ Ioi (0:ℝ), t ^ (-s.re - 1) * (|Real.log t| ^ ν * ‖gB t‖)
      = (Ioi (1:ℝ)).indicator (fun t => (|Bfun (Real.exp (Real.log t))| * (Real.log t)^(ν:ℝ)) * t ^ (-s.re - 1)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    by_cases h : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h]
      have hl : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt h)
      rw [Real.exp_log ht0, abs_of_nonneg hl, Real.rpow_natCast]
      unfold gB; rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs]; ring
    · rw [indicator_of_notMem h]
      unfold gB; rw [indicator_of_notMem h, norm_zero, mul_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, show max (0:ℝ) 1 = 1 by norm_num]
  have hw := integral_Ioi_one_weight (fun u => |Bfun (Real.exp u)| * u^(ν:ℝ)) s.re
  rw [hw]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring)




/-- Q41d-G1j(b): for real α > 1,
  (-1)^ν FB^{(ν)}(α) = ∫_{(0,∞)} B(e^u) u^ν e^{-αu} du  (as a real number cast to ℂ). -/
theorem FB_deriv_real (ν : ℕ) (α : ℝ) (hα : 1 < α) :
    (-1 : ℂ)^ν * iteratedDeriv ν FB (α:ℂ)
      = (((∫ u in Ioi (0:ℝ), Bfun (Real.exp u) * (u^(ν:ℝ) * Real.exp (-(α*u)))) : ℝ) : ℂ) := by
  rw [FB_iteratedDeriv ν (α:ℂ) (by simpa using hα)]
  unfold mellin
  have hind : ∀ t ∈ Ioi (0:ℝ), (t:ℂ) ^ (-(α:ℂ) - 1) • ((Real.log t : ℂ)^ν • gB t)
      = (((Ioi (1:ℝ)).indicator
          (fun t => (Bfun (Real.exp (Real.log t)) * (Real.log t)^(ν:ℝ)) * t ^ (-α - 1)) t : ℝ) : ℂ) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hc : (t:ℂ) ^ (-(α:ℂ) - 1) = ((t ^ (-α - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht0.le]; push_cast; rfl
    by_cases h : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h]
      unfold gB; rw [indicator_of_mem h, hc, Real.exp_log ht0, Real.rpow_natCast]
      simp only [smul_eq_mul]; push_cast; ring
    · rw [indicator_of_notMem h]; unfold gB; rw [indicator_of_notMem h]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_complex_ofReal]
  congr 1
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, show max (0:ℝ) 1 = 1 by norm_num]
  have hw := integral_Ioi_one_weight (fun u => Bfun (Real.exp u) * u^(ν:ℝ)) α
  rw [hw]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring)




/-- Q41d-G1k: step (3) of thm:Gint for FB itself, on the line Re s = α. -/
theorem step3_FB (ν : ℕ) (C α θ A B' q : ℝ) (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (hA : 0 < A) (hB : 0 < B')
    (hle : (α-1) * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ (α-1) * B')
    (hqa : ((α-1)*A/((ν:ℝ)+1)) * exp (1 - (α-1)*A/((ν:ℝ)+1)) ≤ q)
    (hqb : ((α-1)*B'/((ν:ℝ)+1)) * exp (1 - (α-1)*B'/((ν:ℝ)+1)) ≤ q)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (hfin : volume S < ⊤)
    (hBI : ∀ u ∈ Ioc A B' \ S, Bfun (exp u) ≤ C * exp (θ*u)) (t : ℝ) :
    ‖iteratedDeriv ν FB ((α:ℂ) + (t:ℂ) * Complex.I)‖ / (ν.factorial : ℝ)
      ≤ 2*C * (1/(α-θ))^((ν:ℝ)+1)
        + ‖iteratedDeriv ν FB (α:ℂ)‖ / (ν.factorial : ℝ)
        + 2 * ((3 * (Real.log 4 + 4) + 1) * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1))
               + (3 * (Real.log 4 + 4) + 1) * ((α-1)^ν)⁻¹ * (volume S).toReal) := by
  have hre : ((α:ℂ) + (t:ℂ) * Complex.I).re = α := by simp
  have hs : 1 < ((α:ℂ) + (t:ℂ) * Complex.I).re := by rw [hre]; exact hα
  have h1 := FB_deriv_norm_le ν _ hs
  rw [hre] at h1
  have h2 := FB_deriv_real ν α hα
  set J : ℝ := ∫ u in Ioi (0:ℝ), Bfun (Real.exp u) * (u^(ν:ℝ) * Real.exp (-(α*u))) with hJ
  have hnorm : ‖iteratedDeriv ν FB (α:ℂ)‖ = |J| := by
    have := congrArg norm h2
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at this
    exact this
  have h3 := step3_B_full ν C α θ A B' q hα hθα hC hA hB hle hge hqa hqb S hS hS0 hfin hBI
  have hf : 0 < (ν.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ν
  have h4 := div_le_div_of_nonneg_right h1 hf.le
  have h5 : -J / (ν.factorial : ℝ) ≤ |J| / (ν.factorial : ℝ) :=
    div_le_div_of_nonneg_right (neg_le_abs J) hf.le
  rw [hnorm]
  have h6 : -(J / (ν.factorial : ℝ)) = -J / (ν.factorial : ℝ) := by ring
  linarith

#print axioms step3_FB
