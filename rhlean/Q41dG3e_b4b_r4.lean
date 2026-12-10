import Mathlib
section Q4e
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

end Q4e
open Complex Set Metric Filter Topology

/-- Q41c (i): for ρ₁ ≠ ρ₂ with Re ρ₁ + Re ρ₂ ≠ 2α, at most one t ∈ ℝ makes α+it equidistant. -/
theorem equidist_subsingleton (α : ℝ) (ρ₁ ρ₂ : ℂ) (hne : ρ₁ ≠ ρ₂) (hsum : ρ₁.re + ρ₂.re ≠ 2 * α) :
    {t : ℝ | ‖((α:ℂ) + t * I) - ρ₁‖ = ‖((α:ℂ) + t * I) - ρ₂‖}.Subsingleton := by
  have key : ∀ t : ℝ, ‖((α:ℂ) + t * I) - ρ₁‖ = ‖((α:ℂ) + t * I) - ρ₂‖ →
      (α - ρ₁.re)^2 + (t - ρ₁.im)^2 = (α - ρ₂.re)^2 + (t - ρ₂.im)^2 := by
    intro t h
    have h2 := congrArg (fun x : ℝ => x^2) h
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    simp at h2
    nlinarith [h2]
  intro t ht t' ht'
  have e1 := key t ht
  have e2 := key t' ht'
  by_cases hg : ρ₁.im = ρ₂.im
  · exfalso
    rw [hg] at e1
    have : (ρ₂.re - ρ₁.re) * (2*α - ρ₁.re - ρ₂.re) = 0 := by nlinarith [e1]
    rcases mul_eq_zero.mp this with h | h
    · exact hne (Complex.ext (by linarith) hg)
    · exact hsum (by linarith)
  · have : (t - t') * (2*ρ₂.im - 2*ρ₁.im) = 0 := by nlinarith [e1, e2]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd (by linarith : ρ₁.im = ρ₂.im) hg

/-- Q41c (ii): if Z is countable and Re ρ < α on Z (as for zeros of ζ with α > 1), the set of t
for which α+it is equidistant from two distinct points of Z is countable. -/
theorem bad_set_countable (α : ℝ) (Z : Set ℂ) (hZ : Z.Countable) (hre : ∀ ρ ∈ Z, ρ.re < α) :
    {t : ℝ | ∃ ρ₁ ∈ Z, ∃ ρ₂ ∈ Z, ρ₁ ≠ ρ₂ ∧
      ‖((α:ℂ) + t * I) - ρ₁‖ = ‖((α:ℂ) + t * I) - ρ₂‖}.Countable := by
  have hsub : {t : ℝ | ∃ ρ₁ ∈ Z, ∃ ρ₂ ∈ Z, ρ₁ ≠ ρ₂ ∧
      ‖((α:ℂ) + t * I) - ρ₁‖ = ‖((α:ℂ) + t * I) - ρ₂‖} ⊆
      ⋃ p ∈ Z ×ˢ Z, {t : ℝ | p.1 ≠ p.2 ∧ ‖((α:ℂ) + t * I) - p.1‖ = ‖((α:ℂ) + t * I) - p.2‖} := by
    rintro t ⟨ρ₁, h1, ρ₂, h2, hne, heq⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨(ρ₁, ρ₂), ⟨h1, h2⟩, hne, heq⟩
  refine Countable.mono hsub ((hZ.prod hZ).biUnion fun p hp => ?_)
  by_cases hne : p.1 ≠ p.2
  · have hs := equidist_subsingleton α p.1 p.2 hne (by
      have := hre _ hp.1; have := hre _ hp.2; intro h; linarith)
    refine Subsingleton.countable (hs.anti ?_)
    intro t ht
    exact ht.2
  · push Not at hne
    have : {t : ℝ | p.1 ≠ p.2 ∧ ‖((α:ℂ) + t * I) - p.1‖ = ‖((α:ℂ) + t * I) - p.2‖} = ∅ := by
      ext t; simp [hne]
    rw [this]; exact countable_empty

/-- Q41c (iii): in every nonempty open interval there is t such that α+it is not equidistant
from any two distinct points of Z (so its nearest point of Z, when one exists, is unique). -/
theorem exists_good_t (α : ℝ) (Z : Set ℂ) (hZ : Z.Countable) (hre : ∀ ρ ∈ Z, ρ.re < α)
    (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ ρ₁ ∈ Z, ∀ ρ₂ ∈ Z, ρ₁ ≠ ρ₂ →
      ‖((α:ℂ) + t * I) - ρ₁‖ ≠ ‖((α:ℂ) + t * I) - ρ₂‖ := by
  have hd := (bad_set_countable α Z hZ hre).dense_compl ℝ
  obtain ⟨t, ht1, ht2⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab)
  refine ⟨t, ht2, fun ρ₁ h1 ρ₂ h2 hne heq => ht1 ⟨ρ₁, h1, ρ₂, h2, hne, heq⟩⟩



/-- Q41d-0 (i): the zero set of an entire function that is not identically zero is discrete,
hence countable. -/
theorem zeros_discrete (f : ℂ → ℂ) (hf : Differentiable ℂ f) (x : ℂ) (hx : f x ≠ 0) :
    IsClosed (f ⁻¹' {0}) ∧ IsDiscrete (f ⁻¹' {0}) := by
  have hA : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have h := hA.preimage_zero_mem_codiscrete hx
  rw [isClosed_and_discrete_iff]
  intro z
  have h2 := (mem_codiscreteWithin.mp h) z (mem_univ z)
  simpa [sdiff_compl] using h2

theorem zeros_countable (f : ℂ → ℂ) (hf : Differentiable ℂ f) (x : ℂ) (hx : f x ≠ 0) :
    (f ⁻¹' {0}).Countable := by
  have hd := (zeros_discrete f hf x hx).2
  have := hd.to_subtype
  have : TopologicalSpace.SeparableSpace (f ⁻¹' {0}) := inferInstance
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp this)

/-- Q41d-0 (ii): a nearest zero exists. -/
theorem exists_nearest_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s : ℂ)
    (hne : (f ⁻¹' {0}).Nonempty) :
    ∃ ρ ∈ f ⁻¹' {0}, infDist s (f ⁻¹' {0}) = dist s ρ :=
  (isClosed_singleton.preimage hf.continuous).exists_infDist_eq_dist hne s

/-- Q41d-0 (iii): t ↦ dist(α+it, Z) is 1-Lipschitz. -/
theorem infDist_vertical_lipschitz (α : ℝ) (Z : Set ℂ) (t t' : ℝ) :
    |infDist ((α:ℂ) + t * I) Z - infDist ((α:ℂ) + t' * I) Z| ≤ |t - t'| := by
  have h := (lipschitz_infDist_pt Z).dist_le_mul ((α:ℂ) + t * I) ((α:ℂ) + t' * I)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  refine h.trans (le_of_eq ?_)
  rw [Complex.dist_eq]
  have : (α:ℂ) + t * I - ((α:ℂ) + t' * I) = ((t - t' : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]



lemma Z1_ne_zero_of_one_le_re' {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · intro h
    apply riemannZeta_ne_zero_of_one_le_re hs
    rw [riemannZeta_eq_inv_sub_mul h1, h, mul_zero]

lemma zeta1_trivial (n : ℕ) : riemannZeta₁ (-2 * ((n:ℂ) + 1)) = 0 := by
  have hne : (-2 * ((n:ℂ) + 1)) ≠ 1 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hz := riemannZeta_neg_two_mul_nat_add_one n
  have hsub : (-2 * ((n:ℂ) + 1)) - 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [riemannZeta_eq_inv_sub_mul hne] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact absurd (inv_eq_zero.mp h) hsub
  · exact h


/-- Q41d-1: thm:Gint step (2) instantiated with ζ₁ = (s-1)ζ. For α > 1 and a < b there is
t ∈ (a,b), a zero ρ of ζ₁ nearest to α+it, and r' > |α+it-ρ| with r' ≤ |α+it-ρ'| for every
other zero ρ'. -/
theorem zeta1_isolated_nearest (α : ℝ) (hα : 1 < α) (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      ∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ' := by
  set Z := riemannZeta₁ ⁻¹' {0} with hZdef
  have h2 : riemannZeta₁ 2 ≠ 0 := Z1_ne_zero_of_one_le_re' (by norm_num)
  have hdisc := zeros_discrete riemannZeta₁ differentiable_riemannZeta₁ 2 h2
  have hcount := zeros_countable riemannZeta₁ differentiable_riemannZeta₁ 2 h2
  have hre : ∀ ρ ∈ Z, ρ.re < α := by
    intro ρ hρ
    by_contra h
    exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) hρ
  obtain ⟨t, ht, hgood⟩ := exists_good_t α Z hcount hre a b hab
  set s : ℂ := (α:ℂ) + t * I
  have hm2 : (-2:ℂ) ∈ Z := by
    have := zeta1_trivial 0
    simp only [Nat.cast_zero, zero_add, mul_one] at this
    exact this
  have hm4 : (-4:ℂ) ∈ Z := by
    have := zeta1_trivial 1
    norm_num at this
    exact this
  obtain ⟨ρ, hρ, hρd⟩ := hdisc.1.exists_infDist_eq_dist ⟨_, hm2⟩ s
  set Z' := Z \ {ρ}
  have hZ'c : IsClosed Z' := isClosed_of_subset_discrete_closed sdiff_subset hdisc.2 hdisc.1
  have hZ'ne : Z'.Nonempty := by
    by_cases h : ρ = -2
    · exact ⟨-4, hm4, by rw [h]; norm_num⟩
    · exact ⟨-2, hm2, fun e => h (Eq.symm e)⟩
  obtain ⟨ρ2, hρ2, hρ2d⟩ := hZ'c.exists_infDist_eq_dist hZ'ne s
  refine ⟨t, ht, ρ, hρ, dist s ρ2, ?_, ?_⟩
  · have hle : dist s ρ ≤ dist s ρ2 := by rw [← hρd]; exact infDist_le_dist_of_mem hρ2.1
    have hne : dist s ρ ≠ dist s ρ2 := by
      have := hgood ρ hρ ρ2 hρ2.1 (fun e => hρ2.2 e.symm)
      simpa [Complex.dist_eq] using this
    exact lt_of_le_of_ne hle hne
  · intro ρ' h0 hne
    rw [← hρ2d]
    exact infDist_le_dist_of_mem ⟨h0, hne⟩




/-- G3e(b)-2: the choice of t in thm:Gint step (2). Given a zero ρ0 with Re ρ0 > θ, there are t and a
nearest zero ρ to s_t=α+it, isolated with gap r', such that |s_t − ρ| < α − θ. -/
theorem zeta1_nearest_close (α θ : ℝ) (hα : 1 < α) (ρ0 : ℂ) (h0 : riemannZeta₁ ρ0 = 0)
    (hθ : θ < ρ0.re) :
    ∃ t : ℝ, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      (∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ') ∧
      dist ((α:ℂ) + t * I) ρ < α - θ := by
  set η := (ρ0.re - θ) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨t, ht, ρ, hρ, r', hd, hgap⟩ :=
    zeta1_isolated_nearest α hα (ρ0.im - η) (ρ0.im + η) (by linarith)
  refine ⟨t, ρ, hρ, r', hd, hgap, ?_⟩
  have hre0 : ρ0.re < 1 := by
    by_contra h
    exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) h0
  have hle : dist ((α:ℂ) + t * I) ρ ≤ dist ((α:ℂ) + t * I) ρ0 := by
    by_cases hc : ρ0 = ρ
    · rw [hc]
    · exact le_trans hd.le (hgap ρ0 h0 hc)
  have hd0 : dist ((α:ℂ) + t * I) ρ0 ≤ |α - ρ0.re| + |t - ρ0.im| := by
    rw [Complex.dist_eq]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_of_eq ?_)
    simp
  have h1 : |α - ρ0.re| = α - ρ0.re := abs_of_pos (by linarith)
  have h2 : |t - ρ0.im| < η := by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  linarith



/-- helper: any zero ρ1 with α − Re ρ1 < T (and T>0) yields an isolated nearest zero within T of some s_t. -/
theorem close_of_zero (α T : ℝ) (hα : 1 < α) (ρ1 : ℂ) (h1 : riemannZeta₁ ρ1 = 0)
    (hT : α - ρ1.re < T) :
    ∃ t : ℝ, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      (∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ') ∧
      dist ((α:ℂ) + t * I) ρ < T := by
  set η := (T - (α - ρ1.re)) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨t, ht, ρ, hρ, r', hd, hgap⟩ :=
    zeta1_isolated_nearest α hα (ρ1.im - η) (ρ1.im + η) (by linarith)
  refine ⟨t, ρ, hρ, r', hd, hgap, ?_⟩
  have hre1 : ρ1.re < 1 := by
    by_contra h
    exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) h1
  have hle : dist ((α:ℂ) + t * I) ρ ≤ dist ((α:ℂ) + t * I) ρ1 := by
    by_cases hc : ρ1 = ρ
    · rw [hc]
    · exact le_trans hd.le (hgap ρ1 h1 hc)
  have hd0 : dist ((α:ℂ) + t * I) ρ1 ≤ |α - ρ1.re| + |t - ρ1.im| := by
    rw [Complex.dist_eq]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_of_eq ?_)
    simp
  have h1' : |α - ρ1.re| = α - ρ1.re := abs_of_pos (by linarith)
  have h2 : |t - ρ1.im| < η := by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  linarith

/-- G3e(b)-3: step (2) of thm:Gint in full: r(t) < min(δ0, α−θ), δ0 = dist(α, Z). -/
theorem zeta1_nearest_close_delta (α θ : ℝ) (hα : 1 < α) (hθ0 : 0 ≤ θ)
    (hreal : ∀ x : ℝ, 0 < x → x < 1 → riemannZeta₁ (x:ℂ) ≠ 0)
    (ρ0 : ℂ) (h0 : riemannZeta₁ ρ0 = 0) (hθ : θ < ρ0.re) :
    ∃ t : ℝ, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      (∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ') ∧
      dist ((α:ℂ) + t * I) ρ < min (infDist (α:ℂ) (riemannZeta₁ ⁻¹' {0})) (α - θ) := by
  set Z := riemannZeta₁ ⁻¹' {0} with hZ
  set δ0 := infDist (α:ℂ) Z with hδ0
  have hre0 : ρ0.re < 1 := by
    by_contra h
    exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) h0
  by_cases hcase : α - ρ0.re < δ0
  · exact close_of_zero α _ hα ρ0 h0 (lt_min hcase (by linarith))
  · push Not at hcase
    have hZc : IsClosed Z := isClosed_singleton.preimage differentiable_riemannZeta₁.continuous
    obtain ⟨ρ1, hρ1, hd1⟩ := hZc.exists_infDist_eq_dist ⟨ρ0, h0⟩ (α:ℂ)
    have h1 : riemannZeta₁ ρ1 = 0 := hρ1
    have hre1 : ρ1.re < 1 := by
      by_contra h
      exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) h1
    have hdist : dist (α:ℂ) ρ1 = ‖(α:ℂ) - ρ1‖ := Complex.dist_eq _ _
    have him : ρ1.im ≠ 0 := by
      intro hi
      have hρr : ρ1 = (ρ1.re : ℂ) := Complex.ext (by simp) (by rw [hi]; simp)
      by_cases hpos : 0 < ρ1.re
      · exact hreal ρ1.re hpos hre1 (by rw [← hρr]; exact h1)
      · push Not at hpos
        have : ‖(α:ℂ) - ρ1‖ = α - ρ1.re := by
          have e : (α:ℂ) - ρ1 = ((α - ρ1.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hi]
          rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have : δ0 = α - ρ1.re := by rw [hδ0, hd1, hdist, this]
        linarith
    have hlt : α - ρ1.re < δ0 := by
      have hz : ((α:ℂ) - ρ1).im ≠ 0 := by simp [him]
      have := Complex.abs_re_lt_norm.mpr hz
      have hre : ((α:ℂ) - ρ1).re = α - ρ1.re := by simp
      rw [hre, abs_of_pos (by linarith)] at this
      rw [hδ0, hd1, hdist]; exact this
    exact close_of_zero α _ hα ρ1 h1 (lt_min hlt (by linarith))


/-- G3e(b)-4: ζ₁ has no zeros on the real interval (0,1) (from v1.6, riemannZeta_ne_zero_of_mem_Ioo). -/
theorem zeta1_ne_zero_of_mem_Ioo (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : riemannZeta₁ (x:ℂ) ≠ 0 := by
  intro h
  have hx : (x:ℂ) ≠ 1 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  apply riemannZeta_ne_zero_of_mem_Ioo h0 h1
  rw [riemannZeta_eq_inv_sub_mul hx, h, mul_zero]

/-- G3e(b)-4: step (2) of thm:Gint, unconditional form (no hreal hypothesis). -/
theorem gint_step2 (α θ : ℝ) (hα : 1 < α) (hθ0 : 0 ≤ θ)
    (ρ0 : ℂ) (h0 : riemannZeta₁ ρ0 = 0) (hθ : θ < ρ0.re) :
    ∃ t : ℝ, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      (∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ') ∧
      dist ((α:ℂ) + t * I) ρ < min (Metric.infDist (α:ℂ) (riemannZeta₁ ⁻¹' {0})) (α - θ) :=
  zeta1_nearest_close_delta α θ hα hθ0 zeta1_ne_zero_of_mem_Ioo ρ0 h0 hθ


/-- G3e(b)-4b: the α-disc radius r4 ∈ (r, min(δ0, α)) lies in {Re>0, ζ₁≠0}. -/
theorem exists_r4_gt (α r : ℝ) (hα : 0 < α) (hr0 : 0 ≤ r)
    (hr : r < min (Metric.infDist (α:ℂ) (riemannZeta₁ ⁻¹' {0})) α) :
    ∃ r4 : ℝ, 0 < r4 ∧ r < r4 ∧
      closedBall (α:ℂ) r4 ⊆ {s : ℂ | 0 < s.re ∧ riemannZeta₁ s ≠ 0} := by
  set m := min (Metric.infDist (α:ℂ) (riemannZeta₁ ⁻¹' {0})) α with hm
  refine ⟨(r + m)/2, by linarith, by linarith, ?_⟩
  intro z hz
  rw [mem_closedBall] at hz
  have hzm : dist z α < m := lt_of_le_of_lt hz (by linarith)
  have hzα : dist z α < α := lt_of_lt_of_le hzm (min_le_right _ _)
  have hzδ : dist z α < Metric.infDist (α:ℂ) (riemannZeta₁ ⁻¹' {0}) :=
    lt_of_lt_of_le hzm (min_le_left _ _)
  refine ⟨?_, ?_⟩
  · have hre : |z.re - α| ≤ dist z α := by
      rw [Complex.dist_eq]
      have := Complex.abs_re_le_norm (z - (α:ℂ))
      simpa using this
    have := (abs_le.mp (le_trans hre hzα.le)).1
    have h2 : |z.re - α| < α := lt_of_le_of_lt hre hzα
    linarith [(abs_lt.mp h2).1]
  · intro h0
    have hz0 : z ∈ riemannZeta₁ ⁻¹' {0} := h0
    have := Metric.infDist_le_dist_of_mem (x := (α:ℂ)) hz0
    rw [dist_comm] at this
    linarith

#print axioms exists_r4_gt
