import Mathlib
open Complex MeasureTheory Set Filter Topology

/-- Q4d-2b: the finite-range Mellin piece I(s) = ∫_{(1,Y]} f(x) x^{-s-1} dx is entire,
for any real measurable f integrable on (1,Y]. -/
noncomputable def Ifin (f : ℝ → ℝ) (Y : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioc (1:ℝ) Y, (f x : ℂ) * (x : ℂ) ^ (-s - 1)

lemma Ifin_pow_le {Y : ℝ} {x : ℝ} (hx : x ∈ Ioc (1:ℝ) Y) {s z : ℂ} (hz : z ∈ Metric.ball s 1) :
    x ^ (-z - 1).re ≤ Y ^ |s.re| := by
  have hx1 : (1:ℝ) < x := hx.1
  have h1 : |z.re - s.re| ≤ ‖z - s‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : ‖z - s‖ < 1 := by simpa [Metric.mem_ball, dist_eq] using hz
  have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
  calc x ^ (-z - 1).re ≤ x ^ |s.re| := by
        apply Real.rpow_le_rpow_of_exponent_le hx1.le
        simp; linarith [neg_abs_le s.re]
    _ ≤ Y ^ |s.re| := Real.rpow_le_rpow (by linarith) hx.2 (abs_nonneg _)

theorem Ifin_hasDerivAt {f : ℝ → ℝ} (hfm : Measurable f) {Y : ℝ} (hY : 1 < Y)
    (hf : IntegrableOn f (Ioc (1:ℝ) Y)) (s : ℂ) :
    HasDerivAt (Ifin f Y)
      (∫ x in Ioc (1:ℝ) Y, (f x : ℂ) * (-(Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)) s := by
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-z - 1))
      (volume.restrict (Ioc (1:ℝ) Y)) := fun z =>
    (Measurable.mul (by fun_prop) (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-s - 1)) (volume.restrict (Ioc (1:ℝ) Y)) := by
    refine Integrable.mono' (hf.norm.const_mul (Y ^ |s.re|)) (hmeas s) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0, mul_comm]
    exact mul_le_mul_of_nonneg_right (Ifin_pow_le hx (Metric.mem_ball_self one_pos)) (norm_nonneg _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (1:ℝ) Y))
    (F := fun z : ℂ => fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-z - 1))
    (F' := fun z : ℂ => fun x : ℝ => (f x : ℂ) * (-(Real.log x : ℂ)) * (x : ℂ) ^ (-z - 1))
    (x₀ := s) (bound := fun x => (Real.log Y * Y ^ |s.re|) * ‖f x‖) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall hmeas) hint
    ((Measurable.mul (Measurable.mul (by fun_prop) (by fun_prop))
      (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable)
    ?_ (hf.norm.const_mul _) ?_
  · exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx z hz => ?_)
    have hx1 : (1:ℝ) < x := hx.1
    have hx0 : (0:ℝ) < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlogY : Real.log x ≤ Real.log Y := Real.log_le_log hx0 hx.2
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlog0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hp := Ifin_pow_le hx hz
    have : ‖f x‖ * Real.log x * x ^ (-z - 1).re ≤ ‖f x‖ * Real.log Y * Y ^ |s.re| := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlogY (norm_nonneg _)) hp (by positivity)
      exact mul_nonneg (norm_nonneg _) (hlog0.trans hlogY)
    linarith [this, show ‖f x‖ * Real.log Y * Y ^ |s.re| = Real.log Y * Y ^ |s.re| * ‖f x‖ by ring]
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx z _ => ?_)
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    have hx0' : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h := ((hasDerivAt_id z).neg.sub_const 1).const_cpow (c := (x:ℂ)) (Or.inl hx0')
    have hl : Complex.log (x:ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
    have := h.const_mul (f x : ℂ)
    convert this using 1
    · funext y; simp
    · rw [hl]; simp; ring

theorem Ifin_differentiable {f : ℝ → ℝ} (hfm : Measurable f) {Y : ℝ} (hY : 1 < Y)
    (hf : IntegrableOn f (Ioc (1:ℝ) Y)) : Differentiable ℂ (Ifin f Y) :=
  fun s => (Ifin_hasDerivAt hfm hY hf s).differentiableAt

/-- The boundary term -Y^{θ-s}/(θ-s) is holomorphic off s = θ. -/
theorem bdry_differentiableOn (Y θ : ℝ) (hY : 0 < Y) :
    DifferentiableOn ℂ (fun s : ℂ => -((Y:ℂ) ^ ((θ:ℂ) - s)) / ((θ:ℂ) - s)) {s : ℂ | s ≠ θ} := by
  intro s hs
  have hY' : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hd : (θ:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.div _ _ hd
  · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hY') |>.neg
  · exact (differentiableAt_const _).sub differentiableAt_id

#print axioms Ifin_differentiable
#print axioms bdry_differentiableOn
