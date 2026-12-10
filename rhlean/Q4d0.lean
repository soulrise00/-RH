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



open scoped Nat in
/-- Q2 step (b): Pringsheim step. -/
theorem pringsheim_summable {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f)
    {σ : ℝ} (hσ : IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1)) {c : ℝ} (hc : σ < c)
    {F : ℂ → ℂ} {r : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball (c : ℂ) r))
    (hEq : Set.EqOn F (Mn f 0) {s : ℂ | σ < s.re}) {t : ℝ} (ht0 : 0 ≤ t) (htr : t < r) :
    Summable (fun n : ℕ => t ^ n / n ! * ∫ x in Ioi (1:ℝ), f x * Real.log x ^ n * x ^ (-c - 1)) := by
  have hopen : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcmem : (c : ℂ) ∈ {z : ℂ | σ < z.re} := by simpa using hc
  have hI : ∀ n : ℕ, Mn f n (c : ℂ) = (-1) ^ n * ((∫ x in Ioi (1:ℝ), f x * Real.log x ^ n * x ^ (-c - 1) : ℝ) : ℂ) := by
    intro n
    rw [Mn_eq, ← _root_.integral_complex_ofReal]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0:ℝ) ≤ x := by have : (1:ℝ) < x := hx; linarith
    rw [Complex.ofReal_mul, Complex.ofReal_mul (f x * Real.log x ^ n), Complex.ofReal_cpow hx0]
    push_cast; ring_nf
  have hD : ∀ n : ℕ, iteratedDeriv n F (c : ℂ) = Mn f n (c : ℂ) := by
    intro n
    rw [hEq.iteratedDeriv_of_isOpen hopen n hcmem]
    exact iteratedDeriv_M hf hfm hσ n c (by simpa using hc)
  have hz : ((c : ℂ) - t) ∈ Metric.ball (c : ℂ) r := by
    rw [Metric.mem_ball, dist_eq, show (c:ℂ) - t - c = -(t:ℂ) by ring, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ht0]; exact htr
  have hs := Complex.hasSum_taylorSeries_on_ball hF hz
  rw [← Complex.summable_ofReal]
  refine hs.summable.congr (fun n => ?_)
  rw [hD, hI, show (c:ℂ) - t - c = -(t:ℂ) by ring]
  simp only [smul_eq_mul]
  push_cast
  rw [neg_pow, mul_comm ((-1:ℂ)^n), mul_assoc, ← mul_assoc ((-1:ℂ)^n), ← pow_add, ← two_mul, pow_mul]
  norm_num
  field_simp



open scoped Nat in
lemma exp_tsum' (y : ℝ) : Real.exp y = ∑' n : ℕ, y ^ n / n ! := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

open scoped Nat ENNReal in
theorem integrable_shift_of_summable {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f)
    {c t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ n : ℕ, IntegrableOn (fun x : ℝ => f x * Real.log x ^ n * x ^ (-c - 1)) (Ioi 1))
    (hsum : Summable (fun n : ℕ => t ^ n / n ! * ∫ x in Ioi (1:ℝ), f x * Real.log x ^ n * x ^ (-c - 1))) :
    IntegrableOn (fun x : ℝ => f x * x ^ (-(c - t) - 1)) (Ioi 1) := by
  set h : ℕ → ℝ → ℝ := fun n x => t ^ n / n ! * (f x * Real.log x ^ n * x ^ (-c - 1)) with hh
  have hnn : ∀ n, ∀ x, 1 < x → 0 ≤ h n x := fun n x hx => by
    simp only [hh]
    have := hf x hx; have := Real.log_nonneg hx.le
    positivity
  have hpt : ∀ x, 1 < x → f x * x ^ (-(c - t) - 1) = ∑' n, h n x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have e1 : x ^ (-(c - t) - 1) = Real.exp (t * Real.log x) * x ^ (-c - 1) := by
      rw [show -(c - t) - 1 = t + (-c - 1) by ring, Real.rpow_add hx0, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
    rw [e1, exp_tsum']
    simp only [hh]
    rw [← tsum_mul_right, ← tsum_mul_left]
    congr 1; funext n; rw [mul_pow]; ring
  have hmeas : Measurable (fun x : ℝ => f x * x ^ (-(c - t) - 1)) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun x : ℝ => f x * x ^ (-(c - t) - 1)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have := hf x hx; have : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    positivity
  rw [hasFiniteIntegral_iff_ofReal hae]
  have hsumx : ∀ x, 1 < x → Summable (fun n => h n x) := by
    intro x hx
    simp only [hh]
    have := (Real.summable_pow_div_factorial (t * Real.log x)).mul_right (f x * x ^ (-c - 1))
    convert this using 1; funext n; rw [mul_pow]; ring
  have step1 : ∫⁻ x in Ioi (1:ℝ), ENNReal.ofReal (f x * x ^ (-(c - t) - 1))
      = ∫⁻ x in Ioi (1:ℝ), ∑' n, ENNReal.ofReal (h n x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx1 : (1:ℝ) < x := hx
    rw [hpt x hx1, ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n x hx1) (hsumx x hx1)]
  have hint' : ∀ n, IntegrableOn (h n) (Ioi 1) := fun n => (hint n).const_mul _
  have step2 : ∀ n, ∫⁻ x in Ioi (1:ℝ), ENNReal.ofReal (h n x)
      = ENNReal.ofReal (t ^ n / n ! * ∫ x in Ioi (1:ℝ), f x * Real.log x ^ n * x ^ (-c - 1)) := by
    intro n
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint' n)]
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => hnn n x hx)
  rw [step1, lintegral_tsum (fun n => (by fun_prop : Measurable fun x => ENNReal.ofReal (h n x)).aemeasurable)]
  simp_rw [step2]
  have hnn2 : ∀ n, 0 ≤ t ^ n / n ! * ∫ x in Ioi (1:ℝ), f x * Real.log x ^ n * x ^ (-c - 1) := by
    intro n
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx1 : (1:ℝ) < x := hx
    have := hf x hx1; have := Real.log_nonneg hx1.le; have : (0:ℝ) < x := by linarith
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn2 hsum]
  exact ENNReal.ofReal_lt_top



lemma integrable_mono_exp {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f) {a b : ℝ}
    (ha : IntegrableOn (fun x : ℝ => f x * x ^ (-a - 1)) (Ioi 1)) (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ => f x * x ^ (-b - 1)) (Ioi 1) := by
  refine Integrable.mono' ha (by fun_prop : Measurable fun x : ℝ => f x * x ^ (-b - 1)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx1 : (1:ℝ) < x := hx
  have hx0 : (0:ℝ) < x := by linarith
  rw [Real.norm_of_nonneg (by have := hf x hx1; positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (hf x hx1)

/-- Q2: Landau's lemma (Mellin form, half-plane version). PROVEN. -/
theorem landau_mellin {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f) {σ0 σ1 : ℝ}
    (_h10 : σ1 < σ0)
    (hconv : ∀ σ : ℝ, σ0 < σ → IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1))
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | σ1 < s.re})
    (hEq : ∀ s : ℂ, σ0 < s.re → F s = ∫ x in Ioi (1:ℝ), (f x : ℂ) * (x : ℂ) ^ (-s - 1)) :
    ∀ σ : ℝ, σ1 < σ → IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1) := by
  intro σ hσ
  by_contra hnot
  set S : Set ℝ := {u | IntegrableOn (fun x : ℝ => f x * x ^ (-u - 1)) (Ioi 1)} with hS
  have hlow : ∀ u ∈ S, σ ≤ u := by
    intro u hu; by_contra h; push_neg at h
    exact hnot (integrable_mono_exp hf hfm hu h.le)
  have hne : S.Nonempty := ⟨σ0 + 1, hconv _ (by linarith)⟩
  have hbdd : BddBelow S := ⟨σ, hlow⟩
  set a := sInf S with ha
  have haσ : σ ≤ a := le_csInf hne hlow
  have ha1 : σ1 < a := lt_of_lt_of_le hσ haσ
  set c := a + 1 with hc
  obtain ⟨σ', hσ'S, hσ'c⟩ := exists_lt_of_csInf_lt hne (show sInf S < c by rw [← ha, hc]; linarith)
  have haσ' : a ≤ σ' := csInf_le hbdd hσ'S
  -- identity theorem: F = Mn f 0 on Re s > σ'
  have hopen' : IsOpen {s : ℂ | σ' < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : {s : ℂ | σ' < s.re} ⊆ {s : ℂ | σ1 < s.re} := fun s hs => by
    simp only [Set.mem_setOf_eq] at hs ⊢; linarith
  have hFan : AnalyticOnNhd ℂ F {s : ℂ | σ' < s.re} := (hF.mono hsub).analyticOnNhd hopen'
  have hMan : AnalyticOnNhd ℂ (Mn f 0) {s : ℂ | σ' < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen'
    exact (hasDerivAt_Mn hf hfm hσ'S 0 hs).differentiableAt.differentiableWithinAt
  set m := max σ' σ0 + 1
  have hz0 : ((m:ℝ):ℂ) ∈ {s : ℂ | σ' < s.re} := by
    simp only [Set.mem_setOf_eq, Complex.ofReal_re, m]; linarith [le_max_left σ' σ0]
  have hopen0 : IsOpen {s : ℂ | σ0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : F =ᶠ[𝓝 ((m:ℝ):ℂ)] Mn f 0 := by
    refine Filter.eventually_of_mem (hopen0.mem_nhds ?_) (fun s hs => ?_)
    · simp only [Set.mem_setOf_eq, Complex.ofReal_re, m]; linarith [le_max_right σ' σ0]
    · rw [hEq s hs]; unfold Mn; congr 1; funext x; simp
  have hEqOn : Set.EqOn F (Mn f 0) {s : ℂ | σ' < s.re} :=
    hFan.eqOn_of_preconnected_of_eventuallyEq hMan (convex_halfSpace_re_gt σ').isPreconnected hz0 hev
  -- Pringsheim at c with radius r = c - σ1
  have hball : Metric.ball (c:ℂ) (c - σ1) ⊆ {s : ℂ | σ1 < s.re} := by
    intro s hs
    rw [Metric.mem_ball, dist_eq] at hs
    have h1 : |s.re - c| ≤ ‖s - c‖ := by
      have := Complex.abs_re_le_norm (s - c); simpa using this
    have := (abs_lt.mp (lt_of_le_of_lt h1 hs)).1
    simp only [Set.mem_setOf_eq]; linarith
  set t := c - (a + σ1) / 2
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have htr : t < c - σ1 := by simp only [t]; linarith
  have hsum := pringsheim_summable hf hfm hσ'S hσ'c (hF.mono hball) hEqOn ht0 htr
  have hint : ∀ n : ℕ, IntegrableOn (fun x : ℝ => f x * Real.log x ^ n * x ^ (-c - 1)) (Ioi 1) :=
    fun n => integrable_log_pow hf hfm hσ'S hσ'c n
  have hnew := integrable_shift_of_summable hf hfm ht0 hint hsum
  have hmem : c - t ∈ S := hnew
  have := csInf_le hbdd hmem
  simp only [t] at this
  linarith



/-- Q4d-0: Landau's lemma, STRIP version: F only needs to be holomorphic on a horizontal strip
{σ1 < Re s, |Im s| < δ} around the real axis (not a whole half-plane). -/
theorem landau_mellin_strip {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f) {σ0 σ1 δ : ℝ}
    (hδ : 0 < δ)
    (hconv : ∀ σ : ℝ, σ0 < σ → IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1))
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | σ1 < s.re ∧ |s.im| < δ})
    (hEq : ∀ s : ℂ, σ0 < s.re → |s.im| < δ → F s = ∫ x in Ioi (1:ℝ), (f x : ℂ) * (x : ℂ) ^ (-s - 1)) :
    ∀ σ : ℝ, σ1 < σ → IntegrableOn (fun x : ℝ => f x * x ^ (-σ - 1)) (Ioi 1) := by
  intro σ hσ
  by_contra hnot
  set S : Set ℝ := {u | IntegrableOn (fun x : ℝ => f x * x ^ (-u - 1)) (Ioi 1)} with hS
  have hlow : ∀ u ∈ S, σ ≤ u := by
    intro u hu; by_contra h; push_neg at h
    exact hnot (integrable_mono_exp hf hfm hu h.le)
  have hne : S.Nonempty := ⟨σ0 + 1, hconv _ (by linarith)⟩
  have hbdd : BddBelow S := ⟨σ, hlow⟩
  set a := sInf S with ha
  have haσ : σ ≤ a := le_csInf hne hlow
  have ha1 : σ1 < a := lt_of_lt_of_le hσ haσ
  set ε := min δ (a - σ1) / 3 with hε
  have hε0 : 0 < ε := by simp only [hε]; have := lt_min hδ (sub_pos.mpr ha1); linarith
  have hεδ : 3 * ε ≤ δ := by simp only [hε]; linarith [min_le_left δ (a - σ1)]
  have hεa : 3 * ε ≤ a - σ1 := by simp only [hε]; linarith [min_le_right δ (a - σ1)]
  set c := a + ε with hc
  obtain ⟨σ', hσ'S, hσ'c⟩ := exists_lt_of_csInf_lt hne (show sInf S < c by rw [← ha, hc]; linarith)
  have haσ' : a ≤ σ' := csInf_le hbdd hσ'S
  set V : Set ℂ := {s : ℂ | σ' < s.re ∧ |s.im| < δ} with hV
  have hVopen : IsOpen V := by
    show IsOpen ({s : ℂ | σ' < s.re} ∩ {s : ℂ | |s.im| < δ})
    apply IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
    exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hVconv : Convex ℝ V := by
    show Convex ℝ ({s : ℂ | σ' < s.re} ∩ {s : ℂ | |s.im| < δ})
    apply Convex.inter (convex_halfSpace_re_gt σ')
    have : {s : ℂ | |s.im| < δ} = {s : ℂ | s.im < δ} ∩ {s : ℂ | -δ < s.im} := by
      ext s; simp [abs_lt, and_comm]
    rw [this]
    exact (convex_halfSpace_im_lt δ).inter (convex_halfSpace_im_gt (-δ))
  have hsub : V ⊆ {s : ℂ | σ1 < s.re ∧ |s.im| < δ} := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hFan : AnalyticOnNhd ℂ F V := (hF.mono hsub).analyticOnNhd hVopen
  have hMan : AnalyticOnNhd ℂ (Mn f 0) V := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hVopen
    exact (hasDerivAt_Mn hf hfm hσ'S 0 hs.1).differentiableAt.differentiableWithinAt
  set m := max σ' σ0 + 1
  have hz0 : ((m:ℝ):ℂ) ∈ V := by
    refine ⟨?_, by simp [hδ]⟩
    simp only [Complex.ofReal_re, m]; linarith [le_max_left σ' σ0]
  have hW : IsOpen {s : ℂ | σ0 < s.re ∧ |s.im| < δ} := by
    show IsOpen ({s : ℂ | σ0 < s.re} ∩ {s : ℂ | |s.im| < δ})
    apply IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
    exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hev : F =ᶠ[𝓝 ((m:ℝ):ℂ)] Mn f 0 := by
    refine Filter.eventually_of_mem (hW.mem_nhds ?_) (fun s hs => ?_)
    · refine ⟨?_, by simp [hδ]⟩
      simp only [Complex.ofReal_re, m]; linarith [le_max_right σ' σ0]
    · rw [hEq s hs.1 hs.2]; unfold Mn; congr 1; funext x; simp
  have hEqOn : Set.EqOn F (Mn f 0) V :=
    hFan.eqOn_of_preconnected_of_eventuallyEq hMan hVconv.isPreconnected hz0 hev
  classical
  set S1 : Set ℂ := {s : ℂ | σ1 < s.re ∧ |s.im| < δ} with hS1
  set F2 : ℂ → ℂ := fun s => if s ∈ S1 then F s else Mn f 0 s with hF2
  have hF2eq : Set.EqOn F2 (Mn f 0) {s : ℂ | σ' < s.re} := by
    intro s hs
    simp only [hF2]; split_ifs with h
    · exact hEqOn ⟨hs, h.2⟩
    · rfl
  have hball : Metric.ball (c:ℂ) (3 * ε) ⊆ S1 := by
    intro s hs
    rw [Metric.mem_ball, dist_eq] at hs
    have h1 : |s.re - c| ≤ ‖s - c‖ := by
      have := Complex.abs_re_le_norm (s - c); simpa using this
    have h2 : |s.im| ≤ ‖s - c‖ := by
      have := Complex.abs_im_le_norm (s - c); simpa using this
    refine ⟨?_, by linarith⟩
    have := (abs_lt.mp (lt_of_le_of_lt h1 hs)).1
    linarith
  have hF2d : DifferentiableOn ℂ F2 (Metric.ball (c:ℂ) (3 * ε)) := by
    refine (hF.mono hball).congr (fun s hs => ?_)
    simp only [hF2, if_pos (hball hs)]
  have ht0 : (0:ℝ) ≤ 2 * ε := by linarith
  have htr : 2 * ε < 3 * ε := by linarith
  have hsum := pringsheim_summable hf hfm hσ'S hσ'c hF2d hF2eq ht0 htr
  have hint : ∀ n : ℕ, IntegrableOn (fun x : ℝ => f x * Real.log x ^ n * x ^ (-c - 1)) (Ioi 1) :=
    fun n => integrable_log_pow hf hfm hσ'S hσ'c n
  have hnew := integrable_shift_of_summable hf hfm ht0 hint hsum
  have hmem : c - 2 * ε ∈ S := hnew
  have := csInf_le hbdd hmem
  rw [← ha, hc] at this
  linarith

#print axioms landau_mellin_strip
