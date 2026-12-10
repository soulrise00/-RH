import Mathlib
open Complex MeasureTheory Set Filter Topology

theorem mellin_integrableOn_of_re_ge {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f)
    {σ : ℝ} (hσ : IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1)) {s : ℂ} (hs : σ ≤ s.re) :
    IntegrableOn (fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) := by
  refine Integrable.mono' hσ ?_ ?_
  · refine (Measurable.mul (by fun_prop) ?_).aestronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.pow_const _)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx1 : (1:ℝ) < x := hx
    have hx0 : (0:ℝ) < x := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf x hx1),
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    apply mul_le_mul_of_nonneg_left _ (hf x hx1)
    apply Real.rpow_le_rpow_of_exponent_le hx1.le
    simp; linarith

/-- Q2 step (a): derivative of the Mellin integral under the integral sign. -/
theorem mellin_hasDerivAt_of_integrable {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f)
    {σ : ℝ} (hσ : IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1)) {s : ℂ} (hs : σ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ x in Ioi (1:ℝ), (f x : ℂ) * (x : ℂ) ^ (-z - 1))
      (∫ x in Ioi (1:ℝ), (f x : ℂ) * (-(Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)) s := by
  set δ : ℝ := (s.re - σ) / 2 with hδ
  have δpos : 0 < δ := by rw [hδ]; linarith
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (Measurable.mul (by fun_prop) (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1:ℝ)))
    (F := fun z : ℂ => fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-z - 1))
    (F' := fun z : ℂ => fun x : ℝ => (f x : ℂ) * (-(Real.log x : ℂ)) * (x : ℂ) ^ (-z - 1))
    (x₀ := s) (bound := fun x => (1 / δ) * (f x * x ^ (-σ - 1))) (Metric.ball_mem_nhds s δpos)
    (Eventually.of_forall hmeas)
    (mellin_integrableOn_of_re_ge hf hfm hσ hs.le)
    ((Measurable.mul (Measurable.mul (by fun_prop) (by fun_prop))
      (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable)
    ?_ (hσ.const_mul _) ?_
  · exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx z hz => ?_)
    have hx1 : (1:ℝ) < x := hx
    have hx0 : (0:ℝ) < x := by linarith
    have hzre : σ + δ ≤ z.re := by
      have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h2 : ‖z - s‖ < δ := by simpa [Metric.mem_ball, dist_eq] using hz
      have := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
      rw [hδ] at this ⊢; linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hf x hx1), Real.norm_of_nonneg hlog0,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hlog : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le δpos
    have hpow : x ^ (-z - 1).re ≤ x ^ (-(σ + δ) - 1) := by
      apply Real.rpow_le_rpow_of_exponent_le hx1.le; simp; linarith
    have e : x ^ δ * x ^ (-(σ + δ) - 1) = x ^ (-σ - 1) := by
      rw [← Real.rpow_add hx0]; ring_nf
    calc f x * Real.log x * x ^ (-z - 1).re
        ≤ f x * (x ^ δ / δ) * x ^ (-(σ + δ) - 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlog (hf x hx1)) hpow (by positivity)
          exact mul_nonneg (hf x hx1) (by positivity)
      _ = (1 / δ) * (f x * x ^ (-σ - 1)) := by rw [← e]; field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx z _ => ?_)
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    have hx0' : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h := ((hasDerivAt_id z).neg.sub_const 1).const_cpow (c := (x:ℂ)) (Or.inl hx0')
    have hl : Complex.log (x:ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
    have := h.const_mul (f x : ℂ)
    convert this using 1
    · funext y; simp
    · rw [hl]; simp; ring



noncomputable def Mn (f : ℝ → ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (1:ℝ), (f x : ℂ) * (-(Real.log x : ℂ)) ^ n * (x : ℂ) ^ (-s - 1)

lemma integrable_log_pow {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f)
    {σ σ' : ℝ} (hσ : IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1)) (h : σ < σ') (n : ℕ) :
    IntegrableOn (fun x : ℝ => f x * Real.log x ^ n * x ^ (-σ' - 1)) (Ioi 1) := by
  set ε : ℝ := (σ' - σ) / (n + 1) with hε
  have εpos : 0 < ε := by rw [hε]; apply div_pos <;> [linarith; positivity]
  refine Integrable.mono' (hσ.const_mul ((1 / ε) ^ n)) ?_ ?_
  · exact (Measurable.mul (Measurable.mul hfm (by fun_prop)) (by fun_prop)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx1 : (1:ℝ) < x := hx
    have hx0 : (0:ℝ) < x := by linarith
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [Real.norm_of_nonneg (by have := hf x hx1; positivity)]
    have hlog : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le εpos
    have hpow : Real.log x ^ n ≤ (1 / ε) ^ n * x ^ (n * ε) := by
      calc Real.log x ^ n ≤ (x ^ ε / ε) ^ n := pow_le_pow_left₀ hl0 hlog n
        _ = (1 / ε) ^ n * x ^ (n * ε) := by
          rw [div_pow, ← Real.rpow_natCast (x ^ ε), ← Real.rpow_mul hx0.le]; field_simp; ring_nf
          rw [← mul_pow, mul_inv_cancel₀ εpos.ne', one_pow]
    have hexp : x ^ ((n:ℝ) * ε) * x ^ (-σ' - 1) ≤ x ^ (-σ - 1) := by
      rw [← Real.rpow_add hx0]
      apply Real.rpow_le_rpow_of_exponent_le hx1.le
      have : (n:ℝ) * ε ≤ σ' - σ := by
        rw [hε, mul_div_assoc']; rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ σ' - σ := by linarith
        nlinarith
      linarith
    have hfx := hf x hx1
    calc f x * Real.log x ^ n * x ^ (-σ' - 1)
        ≤ f x * ((1 / ε) ^ n * x ^ (n * ε)) * x ^ (-σ' - 1) := by gcongr
      _ = (1 / ε) ^ n * (f x * (x ^ ((n:ℝ) * ε) * x ^ (-σ' - 1))) := by ring
      _ ≤ (1 / ε) ^ n * (f x * x ^ (-σ - 1)) := by gcongr

lemma Mn_eq {f : ℝ → ℝ} (n : ℕ) (z : ℂ) :
    Mn f n z = (-1) ^ n * ∫ x in Ioi (1:ℝ), ((f x * Real.log x ^ n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Mn
  rw [← integral_const_mul]
  congr 1; funext x; push_cast; ring

theorem hasDerivAt_Mn {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f)
    {σ : ℝ} (hσ : IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1)) (n : ℕ) {s : ℂ} (hs : σ < s.re) :
    HasDerivAt (Mn f n) (Mn f (n + 1) s) s := by
  set σ' := (σ + s.re) / 2
  have h1 : σ < σ' := by simp only [σ']; linarith
  have h2 : σ' < s.re := by simp only [σ']; linarith
  have hfn : ∀ x, 1 < x → 0 ≤ f x * Real.log x ^ n := fun x hx =>
    mul_nonneg (hf x hx) (pow_nonneg (Real.log_nonneg hx.le) n)
  have D := mellin_hasDerivAt_of_integrable hfn (by fun_prop) (integrable_log_pow hf hfm hσ h1 n) h2
  have E : Mn f n = fun z => (-1) ^ n * ∫ x in Ioi (1:ℝ), ((f x * Real.log x ^ n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1) := by
    funext z; exact Mn_eq n z
  rw [E]
  convert D.const_mul ((-1:ℂ) ^ n) using 1
  unfold Mn
  rw [← integral_const_mul]
  congr 1; funext x; push_cast; ring

theorem iteratedDeriv_M {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f)
    {σ : ℝ} (hσ : IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1)) :
    ∀ n : ℕ, ∀ s : ℂ, σ < s.re → iteratedDeriv n (Mn f 0) s = Mn f n s := by
  intro n
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv n (Mn f 0) =ᶠ[𝓝 s] Mn f n :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => ih z hz)
    rw [hev.deriv_eq]
    exact (hasDerivAt_Mn hf hfm hσ n hs).deriv



/-! ## Q4e-1: the Mellin transform of the fractional part is holomorphic on Re s > 0 -/

noncomputable def Gfr (s : ℂ) : ℂ := ∫ x in Ioi (1:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

lemma fract_mellin_integrable {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun x : ℝ => Int.fract x * x ^ (-σ - 1)) (Ioi 1) := by
  have hI : IntegrableOn (fun x : ℝ => x ^ (-σ - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine Integrable.mono' hI ?_ ?_
  · exact ((measurable_fract).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    have hp : 0 ≤ x ^ (-σ - 1) := Real.rpow_nonneg hx0.le _
    rw [norm_mul, Real.norm_of_nonneg (Int.fract_nonneg x), Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_left hp (Int.fract_lt_one x).le

theorem Gfr_hasDerivAt {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Gfr (∫ x in Ioi (1:ℝ), ((Int.fract x : ℝ) : ℂ) * (-(Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)) s :=
  mellin_hasDerivAt_of_integrable (f := fun x => Int.fract x) (fun x _ => Int.fract_nonneg x) measurable_fract
    (fract_mellin_integrable (σ := s.re / 2) (by linarith)) (by linarith)

theorem Gfr_differentiableOn : DifferentiableOn ℂ Gfr {s : ℂ | 0 < s.re} :=
  fun _ hs => (Gfr_hasDerivAt hs).differentiableAt.differentiableWithinAt

/-- on the real axis Gfr is real and nonnegative -/
theorem Gfr_real_nonneg {σ : ℝ} (hσ : 0 < σ) :
    Gfr (σ:ℂ) = ((∫ x in Ioi (1:ℝ), Int.fract x * x ^ (-σ - 1) : ℝ) : ℂ) ∧
    0 ≤ ∫ x in Ioi (1:ℝ), Int.fract x * x ^ (-σ - 1) := by
  constructor
  · rw [Gfr, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    simp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0.le]; push_cast; ring_nf
  · apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    exact mul_nonneg (Int.fract_nonneg x) (Real.rpow_nonneg hx0.le _)



/-! ## Q4e-2: Gfr(σ) = termTSum σ  (σ > 0) and Gfr(s) = 1/(s-1) - ζ(s)/s for real s > 1 -/

lemma term_eq_fract (n : ℕ) (s : ℝ) :
    ZetaAsymptotics.term (n + 1) s = ∫ x in ((n:ℝ) + 1)..((n:ℝ) + 1 + 1), Int.fract x * x ^ (-s - 1) := by
  rw [ZetaAsymptotics.term]
  push_cast
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_singleton ((n:ℝ) + 1 + 1)).ae_notMem volume] with x hx hxI
  rw [Set.uIoc_of_le (by linarith)] at hxI
  have hx2 : x < (n:ℝ) + 1 + 1 := lt_of_le_of_ne hxI.2 hx
  have hx0 : (0:ℝ) < x := by linarith [hxI.1, (n.cast_nonneg : (0:ℝ) ≤ n)]
  have hfr : Int.fract x = x - ((n:ℝ) + 1) := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [hxI.1], by linarith, (n:ℤ) + 1, by push_cast; ring⟩
  rw [hfr, show -s - 1 = -(s + 1) by ring, Real.rpow_neg hx0.le, div_eq_mul_inv]

theorem fract_mellin_hasSum {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun n : ℕ => ZetaAsymptotics.term (n + 1) σ) (∫ x in Ioi (1:ℝ), Int.fract x * x ^ (-σ - 1)) := by
  set f : ℝ → ℝ := fun x => Int.fract x * x ^ (-σ - 1) with hf
  have hint := fract_mellin_integrable hσ
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => ZetaAsymptotics.term_nonneg (n + 1) σ)]
  have h1 : Tendsto (fun N : ℕ => ∫ x in (1:ℝ)..((N:ℝ) + 1), f x) atTop (𝓝 (∫ x in Ioi (1:ℝ), f x)) :=
    intervalIntegral_tendsto_integral_Ioi 1 hint
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine h1.congr (fun N => ?_)
  simp_rw [term_eq_fract]
  have hii : ∀ k < N, IntervalIntegrable f volume ((fun k : ℕ => (k:ℝ) + 1) k)
      ((fun k : ℕ => (k:ℝ) + 1) (k + 1)) := by
    intro k _
    simp only
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mpr
    exact hint.mono_set (fun x hx => by
      simp only [Set.mem_Ioi]; have := hx.1; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k:ℝ) + 1) hii
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at hsum
  exact hsum.symm

theorem fract_mellin_eq_real {s : ℝ} (hs : 1 < s) :
    ∫ x in Ioi (1:ℝ), Int.fract x * x ^ (-s - 1) = 1 / (s - 1) - 1 / s * ∑' n : ℕ, 1 / ((n:ℝ) + 1) ^ s := by
  rw [← (fract_mellin_hasSum (by linarith : (0:ℝ) < s)).tsum_eq]
  exact ZetaAsymptotics.termTSum_of_lt hs

/-- Q4e-2: for real s > 1, Gfr s = 1/(s-1) - ζ(s)/s. -/
theorem Gfr_eq_zeta_real {s : ℝ} (hs : 1 < s) :
    Gfr (s:ℂ) = 1 / ((s:ℂ) - 1) - riemannZeta (s:ℂ) / (s:ℂ) := by
  rw [(Gfr_real_nonneg (by linarith : (0:ℝ) < s)).1, fract_mellin_eq_real hs,
    zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  have h : ((∑' n : ℕ, 1 / ((n:ℝ) + 1) ^ s : ℝ) : ℂ) = ∑' n : ℕ, 1 / ((n:ℂ) + 1) ^ (s:ℂ) := by
    rw [Complex.ofReal_tsum]; congr 1; ext n
    rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  rw [h]; ring



/-! ## Q4e-3/4: ζ(s) = s/(s-1) - s·Gfr(s) on Re s > 0, and ζ(σ) < 0 on (0,1) -/

theorem zeta1_eq_Gfr {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * Gfr s := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₁ U :=
    (differentiable_riemannZeta₁.differentiableOn).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (fun s => s - s * (s - 1) * Gfr s) U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    have := Gfr_differentiableOn
    fun_prop
  have hconv : Convex ℝ U := convex_halfSpace_re_gt 0
  have h2 : (2:ℂ) ∈ U := by simp [hU]
  -- agreement on real points s > 1
  have hreal : ∀ x : ℝ, 1 < x → riemannZeta₁ (x:ℂ) = (x:ℂ) - (x:ℂ) * ((x:ℂ) - 1) * Gfr (x:ℂ) := by
    intro x hx
    have hx1 : (x:ℂ) - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
    have hne : (x:ℂ) ≠ 1 := fun h => hx1 (by rw [h]; ring)
    have hz := riemannZeta_eq_inv_sub_mul hne
    rw [Gfr_eq_zeta_real hx, hz]
    field_simp
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (2:ℂ), riemannZeta₁ z = z - z * (z - 1) * Gfr z := by
    let u : ℕ → ℂ := fun n => ((2 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] (2:ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun n : ℕ => (2 + 1 / ((n:ℝ) + 1) : ℝ)) atTop (𝓝 (2 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at this
        have h3 := (Complex.continuous_ofReal.tendsto 2).comp this
        rw [Complex.ofReal_ofNat] at h3
        exact h3
      · refine Eventually.of_forall (fun n => ?_)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
        intro h
        have hre : (2 + 1 / ((n:ℝ) + 1) : ℝ) = 2 := by exact_mod_cast h
        have hp : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    apply hu.frequently
    refine Eventually.frequently (Eventually.of_forall (fun n => ?_))
    exact hreal _ (by have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                      linarith)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hconv.isPreconnected h2 hfreq hs

/-- Q4e-4: ζ(σ) ≠ 0 (indeed < 0) for real σ ∈ (0,1). -/
theorem riemannZeta_ne_zero_of_mem_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ:ℂ) ≠ 0 := by
  obtain ⟨hG, hGnn⟩ := Gfr_real_nonneg h0
  set Gr := ∫ x in Ioi (1:ℝ), Int.fract x * x ^ (-σ - 1)
  have hne : (σ:ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hσ1 : (σ:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hz : riemannZeta (σ:ℂ) = ((σ / (σ - 1) - σ * Gr : ℝ) : ℂ) := by
    rw [riemannZeta_eq_inv_sub_mul hne, zeta1_eq_Gfr (by simpa using h0), hG]
    have : (σ:ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
    push_cast
    field_simp
  rw [hz, Complex.ofReal_ne_zero]
  have ha : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 (by linarith)
  have hb : 0 ≤ σ * Gr := mul_nonneg h0.le hGnn
  linarith



/-! ## Q4d-1: zero-free strip for riemannZeta₁ around the real ray (0,∞) -/

lemma Z1_ne_zero_of_zeta_ne {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) : riemannZeta₁ s ≠ 0 := by
  intro h
  apply hz
  rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]

lemma Z1_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · exact Z1_ne_zero_of_zeta_ne h1 (riemannZeta_ne_zero_of_one_le_re hs)

lemma Z1_ne_zero_real {σ : ℝ} (hσ : 0 < σ) : riemannZeta₁ (σ:ℂ) ≠ 0 := by
  rcases lt_or_ge σ 1 with h | h
  · have hne : (σ:ℂ) ≠ 1 := by
      intro e; have : σ = 1 := by exact_mod_cast e
      linarith
    exact Z1_ne_zero_of_zeta_ne hne (riemannZeta_ne_zero_of_mem_Ioo hσ h)
  · exact Z1_ne_zero_of_one_le_re (by simpa using h)

/-- Q4d-1: for every θ' > 0 there is δ > 0 with riemannZeta₁ ≠ 0 on {θ' ≤ Re s, |Im s| < δ}.
  (Uses only ζ ≠ 0 on Re s ≥ 1 and ζ(σ) ≠ 0 on (0,1) (Q4e), plus compactness; no zero-location input.) -/
theorem Z1_zero_free_strip {θ' : ℝ} (hθ : 0 < θ') :
    ∃ δ > 0, ∀ s : ℂ, θ' ≤ s.re → |s.im| < δ → riemannZeta₁ s ≠ 0 := by
  set K : Set ℂ := (fun x : ℝ => (x:ℂ)) '' Set.Icc θ' 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hU : IsOpen {s : ℂ | riemannZeta₁ s ≠ 0} :=
    isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
  have hKU : K ⊆ {s : ℂ | riemannZeta₁ s ≠ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact Z1_ne_zero_real (lt_of_lt_of_le hθ hx.1)
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ, fun s hre him => ?_⟩
  rcases le_or_gt 1 s.re with h1 | h1
  · exact Z1_ne_zero_of_one_le_re h1
  · apply hsub
    rw [Metric.mem_thickening_iff]
    refine ⟨(s.re:ℂ), ⟨s.re, ⟨hre, h1.le⟩, rfl⟩, ?_⟩
    have he : s - (s.re:ℂ) = (s.im:ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact him

#print axioms Z1_zero_free_strip
