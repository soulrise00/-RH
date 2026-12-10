import Mathlib

namespace A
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


end A

namespace B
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


end B

open Complex intervalIntegral

noncomputable def Vc (s : ℂ) : ℂ := ((2:ℂ) ^ (s + 1) - 3 + (2:ℂ) ^ (-s)) / (s * (s + 1))

lemma icpow (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (r : ℂ) (hr : r ≠ -1) :
    ∫ x in a..b, (x:ℂ) ^ r = ((b:ℂ) ^ (r + 1) - (a:ℂ) ^ (r + 1)) / (r + 1) := by
  apply integral_cpow
  right; refine ⟨hr, ?_⟩
  rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]

lemma cpow_real_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ) :
    (((a * b : ℝ)) : ℂ) ^ z = (a:ℂ) ^ z * (b:ℂ) ^ z := by
  rw [Complex.ofReal_mul]; exact Complex.mul_cpow_ofReal_nonneg ha hb z

/-- Q3a: Mellin transform in X of the kernel v(n/X): for n>0, Re s>0,
 ∫_{n/2}^{n} (2 - n/X) X^{-s-1} dX + ∫_{n}^{2n} (2n/X - 1) X^{-s-1} dX = n^{-s} Vc(s). -/
theorem kernel_mellin (n : ℝ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    (∫ x in (n/2)..n, (2 - (n:ℂ) / x) * (x:ℂ) ^ (-s - 1))
      + (∫ x in n..(2*n), (2 * (n:ℂ) / x - 1) * (x:ℂ) ^ (-s - 1)) = (n:ℂ) ^ (-s) * Vc s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have e : ∀ c : ℂ, ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x ∈ Set.uIcc a b,
      (c / x) * (x:ℂ) ^ (-s - 1) = c * (x:ℂ) ^ (-s - 1 - 1) := by
    intro c a b ha hab x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show (0:ℝ) < x by linarith [hx.1]).ne'
    conv_rhs => rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
    rw [div_eq_mul_inv]; ring
  have h1 : ∀ x ∈ Set.uIcc (n/2) n, (2 - (n:ℂ) / x) * (x:ℂ) ^ (-s - 1)
      = 2 * (x:ℂ) ^ (-s - 1) - (n:ℂ) * (x:ℂ) ^ (-s - 1 - 1) := by
    intro x hx; rw [sub_mul, e _ (n/2) n (by linarith) (by linarith) x hx]
  have h2 : ∀ x ∈ Set.uIcc n (2*n), (2 * (n:ℂ) / x - 1) * (x:ℂ) ^ (-s - 1)
      = 2 * (n:ℂ) * (x:ℂ) ^ (-s - 1 - 1) - (x:ℂ) ^ (-s - 1) := by
    intro x hx; rw [sub_mul, e _ n (2*n) hn (by linarith) x hx]; ring
  have hint : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ r : ℂ, IntervalIntegrable (fun x : ℝ => (x:ℂ) ^ r) MeasureTheory.volume a b := by
    intro a b ha hab r
    apply intervalIntegral.intervalIntegrable_cpow; right
    rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]
  rw [integral_congr h1, integral_congr h2,
    integral_sub ((hint _ _ (by linarith) (by linarith) _).const_mul _) ((hint _ _ (by linarith) (by linarith) _).const_mul _),
    integral_sub ((hint _ _ hn (by linarith) _).const_mul _) (hint _ _ hn (by linarith) _)]
  simp only [integral_const_mul]
  have hr1 : -s - 1 ≠ -1 := by intro h; apply hs0; linear_combination -h
  have hr2 : -s - 1 - 1 ≠ -1 := by intro h; apply hs1; linear_combination -h
  rw [icpow _ _ (by linarith) (by linarith) _ hr1, icpow _ _ (by linarith) (by linarith) _ hr2,
    icpow _ _ hn (by linarith) _ hr1, icpow _ _ hn (by linarith) _ hr2]
  -- rewrite (n/2)^z and (2n)^z
  have hn2 : ((n/2 : ℝ) : ℂ) = ((n * (1/2) : ℝ) : ℂ) := by ring_nf
  have h2n : ((2*n : ℝ) : ℂ) = ((n * 2 : ℝ) : ℂ) := by ring_nf
  rw [hn2, h2n, cpow_real_mul _ _ hn.le (by norm_num), cpow_real_mul _ _ hn.le (by norm_num),
    cpow_real_mul _ _ hn.le (by norm_num), cpow_real_mul _ _ hn.le (by norm_num)]
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : ∀ z : ℂ, (n:ℂ) ^ (z - 1 + 1) = (n:ℂ) ^ z := fun z => by ring_nf
  simp only [sub_add_cancel]
  have hh : ((1/2:ℝ):ℂ) = (2:ℂ)⁻¹ := by push_cast; ring
  have hm1 : ∀ x : ℂ, x ≠ 0 → x ^ (-s - 1) = x ^ (-s) / x := fun x hx => by
    rw [Complex.cpow_sub _ _ hx, Complex.cpow_one]
  have h2c : ((2:ℝ):ℂ) = (2:ℂ) := by norm_num
  rw [hh, h2c, hm1 _ hnc, hm1 _ (by norm_num : (2:ℂ) ≠ 0), hm1 _ (inv_ne_zero (by norm_num : (2:ℂ) ≠ 0)),
    Complex.inv_cpow _ _ (by rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_pos.ne)]
  have hp : (2:ℂ) ^ (-s) = ((2:ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have hp1 : (2:ℂ) ^ (s + 1) = 2 * (2:ℂ) ^ s := by
    rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]; ring
  have hw0 : (2:ℂ) ^ s ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; norm_num
  have hn0 : (n:ℂ) ^ (-s) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  rw [hp]
  unfold Vc
  rw [hp1, hp]
  have hA : -s - 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  have hB : -1 - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  have hC : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hD : -s - 1 + 1 ≠ 0 := by simpa using hC
  have hE : -s - 1 - 1 + 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  field_simp
  ring


open MeasureTheory


noncomputable def vk (u : ℝ) : ℝ := max 0 (min (2 * u - 1) (2 - u))

lemma vk_cont : Continuous vk := by unfold vk; fun_prop

/-- Q3b-1: for n ≥ 2, ∫_{X>1} v(n/X) X^{-s-1} dX = n^{-s} Vc(s)  (Re s > 0). -/
theorem kernel_mellin_Ioi (n : ℝ) (hn : 2 ≤ n) (s : ℂ) (hs : 0 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (vk (n / x) : ℂ) * (x:ℂ) ^ (-s - 1) = (n:ℂ) ^ (-s) * Vc s := by
  have hn0 : 0 < n := by linarith
  set g : ℝ → ℂ := fun x => (vk (n / x) : ℂ) * (x:ℂ) ^ (-s - 1) with hg
  have hzero : ∀ x, 0 < x → (x ≤ n / 2 ∨ 2 * n ≤ x) → vk (n / x) = 0 := by
    intro x hx h
    unfold vk
    apply le_antisymm _ (le_max_left _ _)
    apply max_le le_rfl
    rcases h with h | h
    · have : 2 ≤ n / x := by rw [le_div_iff₀ hx]; linarith
      exact (min_le_right _ _).trans (by linarith)
    · have : n / x ≤ 1 / 2 := by rw [div_le_iff₀ hx]; linarith
      exact (min_le_left _ _).trans (by linarith)
  have hind : Set.EqOn g ((Set.Ioc (n/2) (2*n)).indicator g) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    by_cases hm : x ∈ Set.Ioc (n/2) (2*n)
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hm
      simp only [hg]
      rw [hzero x hx0 (by rcases hm with h | h; left; exact h; right; exact h.le)]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi hind, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])]
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have hcont : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact Complex.continuous_ofReal.continuousAt.comp
        (vk_cont.continuousAt.comp (continuousAt_const.div continuousAt_id hx0.ne'))
    · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne'))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := n) (hcont _ _ (by linarith) (by linarith))
    (hcont _ _ hn0 (by linarith))]
  rw [← kernel_mellin n hn0 s hs]
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : 1 ≤ n / x := by rw [le_div_iff₀ hx0]; linarith [hx.2]
    have h2 : n / x ≤ 2 := by rw [div_le_iff₀ hx0]; linarith [hx.1]
    simp only [hg, vk]
    rw [max_eq_right (by apply le_min <;> linarith), min_eq_right (by linarith)]
    push_cast; ring
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : n / x ≤ 1 := by rw [div_le_iff₀ hx0]; linarith [hx.1]
    have h2 : 1 / 2 ≤ n / x := by rw [le_div_iff₀ hx0]; linarith [hx.2]
    simp only [hg, vk]
    rw [max_eq_right (by apply le_min <;> linarith), min_eq_left (by linarith)]
    push_cast; ring



open ArithmeticFunction

lemma kterm_integrable (n : ℝ) (hn : 2 ≤ n) (s : ℂ) :
    IntegrableOn (fun x : ℝ => (vk (n / x) : ℂ) * (x:ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  have hn0 : 0 < n := by linarith
  have hK : IntegrableOn (fun x : ℝ => (vk (n / x) : ℂ) * (x:ℂ) ^ (-s - 1)) (Set.Icc (n/2) (2*n)) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact Complex.continuous_ofReal.continuousAt.comp
        (vk_cont.continuousAt.comp (continuousAt_const.div continuousAt_id hx0.ne'))
    · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne'))
  apply hK.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro x ⟨hx1, hx2⟩
  have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx1; linarith
  simp only [Set.mem_Icc, not_and_or, not_le] at hx2
  have : vk (n / x) = 0 := by
    unfold vk
    apply le_antisymm _ (le_max_left _ _)
    apply max_le le_rfl
    rcases hx2 with h | h
    · have : 2 < n / x := by rw [lt_div_iff₀ hx0]; linarith
      exact (min_le_right _ _).trans (by linarith)
    · have : n / x < 1 / 2 := by rw [div_lt_iff₀ hx0]; linarith
      exact (min_le_left _ _).trans (by linarith)
  simp [this]

lemma vk_nonneg (u : ℝ) : 0 ≤ vk u := le_max_left _ _

/-- the n-th term F n x = Λ(n) v(n/x) x^{-s-1} -/
noncomputable def Fk (s : ℂ) (n : ℕ) (x : ℝ) : ℂ := (Λ n : ℂ) * ((vk ((n:ℝ) / x) : ℂ) * (x:ℂ) ^ (-s - 1))

lemma Fk_integrable (s : ℂ) (n : ℕ) : IntegrableOn (Fk s n) (Set.Ioi 1) := by
  by_cases hn : 2 ≤ n
  · exact (kterm_integrable n (by exact_mod_cast hn) s).const_mul _
  · have : Λ n = 0 := by
      interval_cases n <;> simp
    have h0 : Fk s n = fun _ => 0 := by funext x; simp [Fk, this]
    rw [h0]; exact MeasureTheory.integrableOn_zero

lemma Fk_integral (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ∫ x in Set.Ioi (1:ℝ), Fk s n x = (Λ n : ℂ) * ((n:ℂ) ^ (-s) * Vc s) := by
  by_cases hn : 2 ≤ n
  · simp only [Fk]
    rw [MeasureTheory.integral_const_mul, kernel_mellin_Ioi n (by exact_mod_cast hn) s hs]
    norm_cast
  · have : Λ n = 0 := by interval_cases n <;> simp
    simp [Fk, this]

lemma Fk_norm (σ : ℝ) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    ((‖Fk (σ:ℂ) n x‖ : ℝ) : ℂ) = Fk (σ:ℂ) n x := by
  have h1 : (x:ℂ) ^ (-(σ:ℂ) - 1) = ((x ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; push_cast; ring_nf
  simp only [Fk, h1]
  rw [show ((Λ n : ℝ) : ℂ) * (((vk (n/x)) : ℂ) * ((x ^ (-σ - 1) : ℝ) : ℂ))
      = (((Λ n) * (vk (n/x) * x ^ (-σ - 1)) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg vonMangoldt_nonneg (mul_nonneg (vk_nonneg _) (Real.rpow_nonneg hx.le _))

/-- Q3b-2: interchange of the von Mangoldt sum with the Mellin integral (Re s > 1). -/
theorem sum_kernel_mellin (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), ∑' n : ℕ, Fk s n x = LSeries (fun n => (Λ n : ℂ)) s * Vc s := by
  have hσ : (1:ℝ) < ((s.re : ℝ) : ℂ).re := by simpa using hs
  -- summability of the norm integrals
  have hnorm : ∀ n : ℕ, ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖ = ∫ x in Set.Ioi (1:ℝ), ‖Fk (s.re:ℂ) n x‖ := by
    intro n
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    simp only [Fk, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  have hreal : ∀ n : ℕ, (((∫ x in Set.Ioi (1:ℝ), ‖Fk (s.re:ℂ) n x‖) : ℝ) : ℂ)
      = (Λ n : ℂ) * ((n:ℂ) ^ (-(s.re:ℂ)) * Vc (s.re:ℂ)) := by
    intro n
    rw [← integral_complex_ofReal, ← Fk_integral (s.re:ℂ) (by simp; linarith) n]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact Fk_norm s.re n x (by have : (1:ℝ) < x := hx; linarith)
  have hsumC : Summable (fun n : ℕ => (Λ n : ℂ) * ((n:ℂ) ^ (-(s.re:ℂ)) * Vc (s.re:ℂ))) := by
    have h := (LSeriesSummable_vonMangoldt hσ).mul_right (Vc (s.re:ℂ))
    refine h.congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_neg, div_eq_mul_inv]; ring
  have hsum : Summable (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) := by
    simp_rw [hnorm]
    rw [← Complex.summable_ofReal]
    simp_rw [hreal]; exact hsumC
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm (fun n => Fk_integrable s n) hsum]
  have hs0 : 0 < s.re := by linarith
  simp_rw [Fk_integral s hs0]
  rw [LSeries, ← tsum_mul_right]
  congr 1; ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_neg, div_eq_mul_inv]; ring

/-- Q3b-2 corollary: = -(ζ'/ζ)(s) · Vc(s). -/
theorem sum_kernel_mellin_zeta (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), ∑' n : ℕ, Fk s n x = -(deriv riemannZeta s / riemannZeta s) * Vc s := by
  rw [sum_kernel_mellin s hs, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div]


lemma Fk_summable_norm (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) := by
  have hσ : (1:ℝ) < ((s.re : ℝ) : ℂ).re := by simpa using hs
  -- summability of the norm integrals
  have hnorm : ∀ n : ℕ, ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖ = ∫ x in Set.Ioi (1:ℝ), ‖Fk (s.re:ℂ) n x‖ := by
    intro n
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    simp only [Fk, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  have hreal : ∀ n : ℕ, (((∫ x in Set.Ioi (1:ℝ), ‖Fk (s.re:ℂ) n x‖) : ℝ) : ℂ)
      = (Λ n : ℂ) * ((n:ℂ) ^ (-(s.re:ℂ)) * Vc (s.re:ℂ)) := by
    intro n
    rw [← integral_complex_ofReal, ← Fk_integral (s.re:ℂ) (by simp; linarith) n]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact Fk_norm s.re n x (by have : (1:ℝ) < x := hx; linarith)
  have hsumC : Summable (fun n : ℕ => (Λ n : ℂ) * ((n:ℂ) ^ (-(s.re:ℂ)) * Vc (s.re:ℂ))) := by
    have h := (LSeriesSummable_vonMangoldt hσ).mul_right (Vc (s.re:ℂ))
    refine h.congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_neg, div_eq_mul_inv]; ring
  have hsum : Summable (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) := by
    simp_rw [hnorm]
    rw [← Complex.summable_ofReal]
    simp_rw [hreal]; exact hsumC
  exact hsum

/-- Q3e-1: the tsum Σ' Fk is integrable on (1,∞). -/
lemma tsum_Fk_integrable (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun x => ∑' n : ℕ, Fk s n x) (Set.Ioi 1) := by
  refine ⟨AEStronglyMeasurable.tsum (fun n => (Fk_integrable s n).aestronglyMeasurable), ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x in Set.Ioi 1, ‖∑' n : ℕ, Fk s n x‖ₑ
      ≤ ∫⁻ x in Set.Ioi 1, ∑' n : ℕ, ‖Fk s n x‖ₑ := lintegral_mono (fun x => eNorm_tsum_le_tsum_eNorm)
    _ = ∑' n : ℕ, ∫⁻ x in Set.Ioi 1, ‖Fk s n x‖ₑ :=
        lintegral_tsum (fun n => (Fk_integrable s n).aestronglyMeasurable.eNorm)
    _ = ∑' n : ℕ, ENNReal.ofReal (∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) := by
        congr 1; ext n; exact (ofReal_integral_norm_eq_lintegral_eNorm (Fk_integrable s n)).symm
    _ = ENNReal.ofReal (∑' n : ℕ, ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun x => norm_nonneg _))
          (Fk_summable_norm s hs)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem mellin_main_term (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (3/4 : ℂ) * (x:ℂ) ^ (-s) = (3/4) / (s - 1) := by
  rw [MeasureTheory.integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) (by norm_num)]
  have h1 : s - 1 ≠ 0 := by
    intro h; have : (s - 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have h2 : -s + 1 ≠ 0 := by intro h; apply h1; linear_combination -h
  simp
  field_simp
  ring

/-- B(x) = Σ_n Λ(n) v(n/x) - (3/4) x. -/
noncomputable def Bfun (x : ℝ) : ℝ := (∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) - 3/4 * x

/-- Q3 (full Mellin identity, Prop 2.4): Re s > 1 ⇒
  ∫_1^∞ B(x) x^{-s-1} dx = -V(s) ζ'/ζ(s) - (3/4)/(s-1). -/
theorem mellin_B (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1)
      = -(deriv riemannZeta s / riemannZeta s) * Vc s - (3/4) / (s - 1) := by
  have hpt : Set.EqOn (fun x : ℝ => (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1))
      (fun x => (∑' n : ℕ, Fk s n x) - (3/4 : ℂ) * (x:ℂ) ^ (-s)) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hcp : (x:ℂ) ^ (-s) = (x:ℂ) * (x:ℂ) ^ (-s - 1) := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hxc, Complex.cpow_one]; ring_nf
    simp only [Bfun, Fk]
    push_cast
    rw [sub_mul, ← tsum_mul_right, hcp]
    congr 1
    · congr 1; ext n; push_cast; ring
    · ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub (tsum_Fk_integrable s hs)
    ((integrableOn_Ioi_cpow_of_lt (a := -s) (by simp; linarith) one_pos).const_mul _),
    sum_kernel_mellin_zeta s hs, mellin_main_term s hs]



/-! ## Q4b: formal statement of G and the nonnegative function used in the Landau step -/

open Filter Topology

/-- Proposition G: B(X) ≤ C √X (log 2X)^a for X ≥ X0. -/
def PropG (C a X0 : ℝ) : Prop := ∀ x : ℝ, X0 ≤ x → Bfun x ≤ C * Real.sqrt x * Real.log (2 * x) ^ a

lemma Bfun_lower (x : ℝ) : -(3/4) * x ≤ Bfun x := by
  unfold Bfun
  have : 0 ≤ ∑' n : ℕ, Λ n * vk ((n:ℝ) / x) :=
    tsum_nonneg (fun n => mul_nonneg vonMangoldt_nonneg (vk_nonneg _))
  linarith

lemma eventually_bound (C a θ : ℝ) (ha : 0 ≤ a) (hθ : 1/2 < θ) :
    ∀ᶠ x in atTop, C * Real.sqrt x * Real.log (2 * x) ^ a ≤ x ^ θ := by
  have hlo := isLittleO_log_rpow_rpow_atTop a (by linarith : 0 < θ - 1/2)
  set K : ℝ := |C| * 2 ^ a + 1 with hKdef
  have hK : 0 < K := by positivity
  have h1 := hlo.bound (by positivity : 0 < 1 / K)
  filter_upwards [h1, eventually_ge_atTop (2:ℝ)] with x hx hx2
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl2 : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_le_log (by norm_num) hx2
    linarith
  have hl2' : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hpow : Real.log (2 * x) ^ a ≤ 2 ^ a * Real.log x ^ a := by
    rw [← Real.mul_rpow (by norm_num) hlogx]
    exact Real.rpow_le_rpow hl2' hl2 ha
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have hsq : Real.sqrt x * x ^ (θ - 1/2) = x ^ θ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; ring_nf
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le _
  calc C * Real.sqrt x * Real.log (2 * x) ^ a
      ≤ |C| * Real.sqrt x * Real.log (2 * x) ^ a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg x))
          (Real.rpow_nonneg hl2' _)
    _ ≤ |C| * Real.sqrt x * (2 ^ a * Real.log x ^ a) := by gcongr
    _ ≤ |C| * Real.sqrt x * (2 ^ a * (1 / K * x ^ (θ - 1/2))) := by gcongr
    _ = (|C| * 2 ^ a / K) * (Real.sqrt x * x ^ (θ - 1/2)) := by ring
    _ ≤ 1 * x ^ θ := by
        rw [hsq]
        apply mul_le_mul_of_nonneg_right _ hxθ
        rw [div_le_one hK]; linarith
    _ = x ^ θ := one_mul _

/-- Q4b: under G (a ≥ 0) and θ > 1/2, there is Y ≥ max(X0,1) with B(x) ≤ x^θ for x ≥ Y. -/
theorem G_eventually_le {C a X0 θ : ℝ} (hG : PropG C a X0) (ha : 0 ≤ a) (hθ : 1/2 < θ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ X0 ≤ Y ∧ ∀ x, Y ≤ x → Bfun x ≤ x ^ θ := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (eventually_bound C a θ ha hθ)
  refine ⟨max (max Y0 X0) 1, le_max_right _ _, (le_max_right _ _).trans (le_max_left _ _), fun x hx => ?_⟩
  have h1 : Y0 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have h2 : X0 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  exact (hG x h2).trans (hY0 x h1)

/-- the Landau function f(x) = 1_{x ≥ Y} (x^θ - B(x)) -/
noncomputable def fLan (Y θ : ℝ) (x : ℝ) : ℝ := if Y ≤ x then x ^ θ - Bfun x else 0

lemma fLan_nonneg {Y θ : ℝ} (hY : ∀ x, Y ≤ x → Bfun x ≤ x ^ θ) (x : ℝ) : 0 ≤ fLan Y θ x := by
  unfold fLan; split_ifs with h
  · linarith [hY x h]
  · exact le_rfl

lemma fLan_le {Y θ : ℝ} (hθ : θ ≤ 1) {x : ℝ} (hx : 1 ≤ x) : fLan Y θ x ≤ 7/4 * x := by
  unfold fLan; split_ifs with h
  · have h1 : x ^ θ ≤ x := by
      calc x ^ θ ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hθ
        _ = x := Real.rpow_one x
    linarith [Bfun_lower x]
  · linarith



/-! ## Q4c-1: measurability of B and of the Landau function -/

lemma vk_continuous : Continuous vk := by
  unfold vk; fun_prop

lemma vk_eq_zero_of_ge {u : ℝ} (hu : 2 ≤ u) : vk u = 0 := by
  unfold vk
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

lemma vk_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : vk u = 0 := by
  unfold vk
  apply max_eq_left
  exact (min_le_left _ _).trans (by linarith)

lemma Bterm_summable (x : ℝ) : Summable (fun n : ℕ => Λ n * vk ((n:ℝ) / x)) := by
  apply summable_of_ne_finset_zero (s := Finset.range (⌈2 * |x|⌉₊ + 1))
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  have hn' : (2 * |x| : ℝ) < n := by
    have h1 : (2 * |x|) ≤ (⌈2 * |x|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * |x|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [vk_eq_zero_of_nonpos, mul_zero]
    exact div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx.le
  · subst hx; rw [div_zero, vk_eq_zero_of_nonpos le_rfl, mul_zero]
  · rw [vk_eq_zero_of_ge, mul_zero]
    rw [abs_of_pos hx] at hn'
    rw [le_div_iff₀ hx]; linarith

lemma Bfun_measurable : Measurable Bfun := by
  have hS : Measurable (fun x : ℝ => ∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) := by
    apply measurable_of_tendsto_metrizable
      (f := fun N (x : ℝ) => ∑ n ∈ Finset.range N, Λ n * vk ((n:ℝ) / x))
    · intro N
      apply Finset.measurable_sum
      intro n _
      exact measurable_const.mul (vk_continuous.measurable.comp (measurable_const.div measurable_id))
    · rw [tendsto_pi_nhds]
      intro x
      exact (Bterm_summable x).hasSum.tendsto_sum_nat
  unfold Bfun
  exact hS.sub (measurable_const.mul measurable_id)

lemma fLan_measurable (Y θ : ℝ) : Measurable (fLan Y θ) := by
  unfold fLan
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_id.pow_const θ).sub Bfun_measurable



/-! ## Q4c-2: Mellin transform of the Landau function -/

lemma B_pt (s : ℂ) : Set.EqOn (fun x : ℝ => (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1))
      (fun x => (∑' n : ℕ, Fk s n x) - (3/4 : ℂ) * (x:ℂ) ^ (-s)) (Set.Ioi 1) := by
  intro x hx
  have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
  have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hcp : (x:ℂ) ^ (-s) = (x:ℂ) * (x:ℂ) ^ (-s - 1) := by
    rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hxc, Complex.cpow_one]; ring_nf
  simp only [Bfun, Fk]
  push_cast
  rw [sub_mul, ← tsum_mul_right, hcp]
  congr 1
  · congr 1; ext n; push_cast; ring
  · ring

lemma B_mellin_integrable (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  have h := (tsum_Fk_integrable s hs).sub
    ((integrableOn_Ioi_cpow_of_lt (a := -s) (by simp; linarith) one_pos).const_mul (3/4 : ℂ))
  exact h.congr_fun (B_pt s).symm measurableSet_Ioi

/-- Q4c-2: for Y > 1, θ < Re s, Re s > 1:
  ∫_1^∞ f(x) x^{-s-1} dx = -Y^{θ-s}/(θ-s) + V(s) ζ'/ζ(s) + (3/4)/(s-1) + ∫_1^Y B(x) x^{-s-1} dx. -/
theorem mellin_fLan {Y θ : ℝ} (hY : 1 < Y) (s : ℂ) (hs : 1 < s.re) (hθ : θ < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (fLan Y θ x : ℂ) * (x:ℂ) ^ (-s - 1)
      = -(Y:ℂ) ^ ((θ:ℂ) - s) / ((θ:ℂ) - s) + (deriv riemannZeta s / riemannZeta s) * Vc s
        + (3/4) / (s - 1) + ∫ x in Set.Ioc (1:ℝ) Y, (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1) := by
  set g1 : ℝ → ℂ := fun x => (x:ℂ) ^ ((θ:ℂ) - s - 1) with hg1
  set g2 : ℝ → ℂ := fun x => (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1) with hg2
  have hY0 : (0:ℝ) < Y := by linarith
  have hpt : Set.EqOn (fun x : ℝ => (fLan Y θ x : ℂ) * (x:ℂ) ^ (-s - 1))
      ((Set.Ici Y).indicator (fun x => g1 x - g2 x)) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    by_cases hxY : Y ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici Y from hxY)]
      simp only [fLan, if_pos hxY, hg1, hg2]
      push_cast
      rw [Complex.ofReal_cpow hx0.le, sub_mul, ← Complex.cpow_add _ _ hxc]
      congr 2; ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici Y from hxY)]
      simp [fLan, if_neg hxY]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ici]
  have hset : Set.Ioi (1:ℝ) ∩ Set.Ici Y = Set.Ici Y := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  rw [hset, integral_Ici_eq_integral_Ioi]
  have hi1 : IntegrableOn g1 (Set.Ioi Y) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hY0
  have hi2 : IntegrableOn g2 (Set.Ioi Y) :=
    (B_mellin_integrable s hs).mono_set (Set.Ioi_subset_Ioi hY.le)
  rw [integral_sub hi1 hi2]
  have h1 : ∫ x in Set.Ioi Y, g1 x = -(Y:ℂ) ^ ((θ:ℂ) - s) / ((θ:ℂ) - s) := by
    simp only [hg1]
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) hY0]
    congr 2 <;> ring
  have hsplit : ∫ x in Set.Ioi (1:ℝ), g2 x
      = (∫ x in Set.Ioc (1:ℝ) Y, g2 x) + ∫ x in Set.Ioi Y, g2 x := by
    rw [← setIntegral_union _ measurableSet_Ioi
      ((B_mellin_integrable s hs).mono_set Set.Ioc_subset_Ioi_self) hi2,
      Set.Ioc_union_Ioi_eq_Ioi hY.le]
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.mpr hx')
  have hB : ∫ x in Set.Ioi (1:ℝ), g2 x
      = -(deriv riemannZeta s / riemannZeta s) * Vc s - (3/4) / (s - 1) := mellin_B s hs
  rw [h1]
  linear_combination (-1 : ℂ) * hB + hsplit



/-! ## Q4d-2a: continuation of V ζ'/ζ + (3/4)/(s-1) through s = 1 -/

lemma Vc_one : Vc 1 = 3/4 := by
  unfold Vc
  rw [show (1:ℂ) + 1 = ((2:ℕ):ℂ) by norm_num, Complex.cpow_natCast, Complex.cpow_neg_one]
  norm_num

lemma Vc_differentiableOn : DifferentiableOn ℂ Vc {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  apply DifferentiableAt.differentiableWithinAt
  have hN1 : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ) ^ (z + 1)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.add_const 1) (Or.inl two_ne_zero)
  have hN2 : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ) ^ (-z)) s :=
    DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl two_ne_zero)
  have hN : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ) ^ (z + 1) - 3 + (2:ℂ) ^ (-z)) s :=
    (hN1.sub_const 3).add hN2
  have hD : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  have h0 : s ≠ 0 := by intro h; rw [h] at hs'; simp at hs'
  have h1 : s + 1 ≠ 0 := by
    intro h; have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  exact hN.div hD (mul_ne_zero h0 h1)

lemma dslope_Vc_differentiableOn : DifferentiableOn ℂ (dslope Vc 1) {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [differentiableOn_dslope (hU.mem_nhds (by simp))]
  exact Vc_differentiableOn

lemma logderiv_Z1_differentiableOn {U : Set ℂ} (hU : ∀ s ∈ U, riemannZeta₁ s ≠ 0) :
    DifferentiableOn ℂ (fun s => deriv riemannZeta₁ s / riemannZeta₁ s) U := by
  have hd : Differentiable ℂ (deriv riemannZeta₁) := by
    have := (differentiable_riemannZeta₁.differentiableOn (s := Set.univ)).deriv isOpen_univ
    exact fun z => (this z (Set.mem_univ z)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  exact hd.differentiableOn.div differentiable_riemannZeta₁.differentiableOn hU

/-- Q4d-2a: for s ≠ 1 with riemannZeta₁ s ≠ 0,
  V(s) ζ'/ζ(s) + (3/4)/(s-1) = V(s) Z₁'/Z₁(s) − (dslope V 1)(s). The RHS is holomorphic
  wherever Re s > 0 and Z₁ ≠ 0 (including s = 1). -/
theorem logderiv_split {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta₁ s ≠ 0) :
    Vc s * (deriv riemannZeta s / riemannZeta s) + (3/4) / (s - 1)
      = Vc s * (deriv riemannZeta₁ s / riemannZeta₁ s) - dslope Vc 1 s := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1,
    dslope_of_ne _ hs1, slope_def_field, Vc_one]
  field_simp
  ring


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


/-- Q4d-2c (i): Bfun is integrable on (1,Y]. -/
lemma Bfun_integrableOn_Ioc {Y : ℝ} (hY : 1 < Y) : IntegrableOn Bfun (Ioc (1:ℝ) Y) := by
  have hg := (B_mellin_integrable 2 (by norm_num)).mono_set (show Ioc (1:ℝ) Y ⊆ Ioi 1 from Set.Ioc_subset_Ioi_self)
  refine Integrable.mono' (hg.norm.const_mul (Y ^ 3)) Bfun_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
  have hx0 : (0:ℝ) < x := by linarith [hx.1]
  rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (-(2:ℂ) - 1).re = -3 := by norm_num
  rw [hre]
  have e : x ^ (-3:ℝ) = (x ^ 3)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  rw [e]
  have hx3 : x ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hx0.le hx.2 3
  have hx3p : 0 < x ^ 3 := by positivity
  rw [show Y ^ 3 * (‖Bfun x‖ * (x ^ 3)⁻¹) = ‖Bfun x‖ * (Y ^ 3 / x ^ 3) by ring]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_div hx3p).mpr hx3)

/-- Q4d-2c (ii): the continued Landau right-hand side. -/
noncomputable def Rhat (Y θ : ℝ) (s : ℂ) : ℂ :=
  -((Y:ℂ) ^ ((θ:ℂ) - s)) / ((θ:ℂ) - s)
    + (Vc s * (deriv riemannZeta₁ s / riemannZeta₁ s) - dslope Vc 1 s) + Ifin Bfun Y s

theorem Rhat_differentiableOn {Y θ : ℝ} (hY : 1 < Y) {U : Set ℂ} (hU0 : U ⊆ {s : ℂ | 0 < s.re})
    (hUθ : ∀ s ∈ U, s ≠ (θ:ℂ)) (hUz : ∀ s ∈ U, riemannZeta₁ s ≠ 0) :
    DifferentiableOn ℂ (Rhat Y θ) U := by
  have h1 := (bdry_differentiableOn Y θ (by linarith)).mono (fun s hs => hUθ s hs)
  have h2 := (Vc_differentiableOn.mono hU0).mul (logderiv_Z1_differentiableOn hUz)
  have h3 := dslope_Vc_differentiableOn.mono hU0
  have h4 := (Ifin_differentiable Bfun_measurable hY (Bfun_integrableOn_Ioc hY)).differentiableOn (s := U)
  exact (h1.add (h2.sub h3)).add h4

/-- Q4d-2c (iii): for Re s > 1, Re s > θ, the Mellin integral of fLan equals Rhat. -/
theorem mellin_fLan_eq_Rhat {Y θ : ℝ} (hY : 1 < Y) (s : ℂ) (hs : 1 < s.re) (hθ : θ < s.re) :
    ∫ x in Ioi (1:ℝ), (fLan Y θ x : ℂ) * (x:ℂ) ^ (-s - 1) = Rhat Y θ s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hz : riemannZeta₁ s ≠ 0 := by
    intro h; apply riemannZeta_ne_zero_of_one_le_re hs.le
    rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
  have hsp := logderiv_split hs1 hz
  rw [mellin_fLan hY s hs hθ]
  unfold Rhat Ifin
  linear_combination hsp


open MeasureTheory Set Filter Topology

/-- Q4d-3: under the one-sided bound B(x) ≤ x^θ for x ≥ Y (0<θ<1, Y>1), the Mellin integral of the
nonnegative Landau function fLan converges for every real σ > θ', for every θ' with θ < θ'. -/
theorem fLan_converges {Y θ θ' : ℝ} (hY : 1 < Y) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθθ' : θ < θ')
    (hB : ∀ x, Y ≤ x → Bfun x ≤ x ^ θ) :
    ∀ σ : ℝ, θ' < σ → IntegrableOn (fun x : ℝ => fLan Y θ x * x ^ (-σ - 1)) (Ioi 1) := by
  have hθ'0 : 0 < θ' := by linarith
  obtain ⟨δ, hδ, hz⟩ := B.Z1_zero_free_strip hθ'0
  have hconv : ∀ σ : ℝ, 1 < σ → IntegrableOn (fun x : ℝ => fLan Y θ x * x ^ (-σ - 1)) (Ioi 1) := by
    intro σ hσ
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -σ) (by linarith) one_pos).const_mul (7/4))
      ((fLan_measurable Y θ).mul (by fun_prop)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx1 : (1:ℝ) < x := hx
    have hx0 : (0:ℝ) < x := by linarith
    have hfn := fLan_nonneg hB x
    rw [Real.norm_of_nonneg (mul_nonneg hfn (Real.rpow_nonneg hx0.le _))]
    have e : x * x ^ (-σ - 1) = x ^ (-σ) := by
      rw [← Real.rpow_one_add' hx0.le (by linarith)]; ring_nf
    calc fLan Y θ x * x ^ (-σ - 1) ≤ (7/4 * x) * x ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right (fLan_le hθ1.le hx1.le) (Real.rpow_nonneg hx0.le _)
      _ = 7/4 * x ^ (-σ) := by rw [← e]; ring
  refine A.landau_mellin_strip (fun x _ => fLan_nonneg hB x) (fLan_measurable Y θ) (σ0 := 1) hδ hconv
    (F := Rhat Y θ) ?_ ?_
  · apply Rhat_differentiableOn hY
    · intro s hs; exact lt_trans hθ'0 hs.1
    · intro s hs h; have := hs.1; rw [h] at this; simp at this; linarith
    · intro s hs; exact hz s hs.1.le hs.2
  · intro s hs _
    exact (mellin_fLan_eq_Rhat hY s hs (by linarith)).symm


-- Q1 lemmas (from RhleanQ1.lean)

lemma two_cpow_ne_zero (s : ℂ) : (2:ℂ) ^ s ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; norm_num

lemma numer_factor (s : ℂ) :
    (2:ℂ) ^ (s + 1) - 3 + (2:ℂ) ^ (-s)
      = (2 * (2:ℂ) ^ s - 1) * ((2:ℂ) ^ s - 1) / (2:ℂ) ^ s := by
  have h0 := two_cpow_ne_zero s
  rw [Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_one, Complex.cpow_neg]
  field_simp
  ring

lemma norm_two_cpow (s : ℂ) : ‖(2:ℂ) ^ s‖ = (2:ℝ) ^ s.re := by
  have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) s
  simpa using this

theorem Vc_ne_zero {s : ℂ} (hs : 0 < s.re) : Vc s ≠ 0 := by
  have hw : (1:ℝ) < ‖(2:ℂ) ^ s‖ := by
    rw [norm_two_cpow]; exact Real.one_lt_rpow (by norm_num) hs
  have h1 : (2:ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : (2:ℂ) ^ s = 1 := sub_eq_zero.mp h
    rw [this, norm_one] at hw; exact lt_irrefl _ hw
  have h2 : 2 * (2:ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : 2 * (2:ℂ) ^ s = 1 := sub_eq_zero.mp h
    have hn : ‖2 * (2:ℂ) ^ s‖ = 1 := by rw [this, norm_one]
    rw [norm_mul] at hn
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [this] at hn
    linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  unfold Vc
  rw [numer_factor]
  exact div_ne_zero (div_ne_zero (mul_ne_zero h2 h1) (two_cpow_ne_zero s)) (mul_ne_zero hs0 hs1)



lemma Z1_two_ne_zero : riemannZeta₁ 2 ≠ 0 := by
  have h2 : (2:ℂ) ≠ 1 := by norm_num
  intro h; apply riemannZeta_ne_zero_of_one_le_re (s := 2) (by simp)
  rw [riemannZeta_eq_inv_sub_mul h2, h, mul_zero]

/-- Q4d-4: under B(x) ≤ x^θ for x ≥ Y (1<Y, 0<θ<1), riemannZeta₁ (hence ζ) has no zero with Re ρ > θ', any θ' > θ. -/
theorem Z1_ne_zero_right {Y θ θ' : ℝ} (hY : 1 < Y) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθθ' : θ < θ') (hθ'1 : θ' < 1)
    (hB : ∀ x, Y ≤ x → Bfun x ≤ x ^ θ) : ∀ ρ : ℂ, θ' < ρ.re → riemannZeta₁ ρ ≠ 0 := by
  have hθ'0 : 0 < θ' := by linarith
  have hconv := fLan_converges hY hθ0 hθ1 hθθ' hB
  set Mn : ℂ → ℂ := fun z => ∫ x in Ioi (1:ℝ), (fLan Y θ x : ℂ) * (x:ℂ) ^ (-z - 1) with hMn
  set bd : ℂ → ℂ := fun s => -((Y:ℂ) ^ ((θ:ℂ) - s)) / ((θ:ℂ) - s) with hbd
  set G : ℂ → ℂ := fun s => Mn s - bd s + dslope Vc 1 s - Ifin Bfun Y s with hG
  set U : Set ℂ := {s | θ' < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hGd : DifferentiableOn ℂ G U := by
    intro s hs
    have hs' : θ' < s.re := hs
    apply DifferentiableAt.differentiableWithinAt
    have h1 : DifferentiableAt ℂ Mn s := by
      have hσ := hconv ((θ' + s.re) / 2) (by linarith)
      exact (A.mellin_hasDerivAt_of_integrable (fun x _ => fLan_nonneg hB x) (fLan_measurable Y θ) hσ
        (by linarith)).differentiableAt
    have hsθ : s ≠ (θ:ℂ) := by intro h; rw [h] at hs'; simp at hs'; linarith
    have h2 : DifferentiableAt ℂ bd s :=
      (bdry_differentiableOn Y θ (by linarith) s hsθ).differentiableAt (isOpen_compl_singleton.mem_nhds hsθ)
    have hs0 : 0 < s.re := by linarith
    have h3 : DifferentiableAt ℂ (dslope Vc 1) s :=
      (dslope_Vc_differentiableOn s hs0).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0)
    have h4 : DifferentiableAt ℂ (Ifin Bfun Y) s := Ifin_differentiable Bfun_measurable hY (Bfun_integrableOn_Ioc hY) s
    exact ((h1.sub h2).add h3).sub h4
  have hZd : Differentiable ℂ riemannZeta₁ := differentiable_riemannZeta₁
  have hdZ : Differentiable ℂ (deriv riemannZeta₁) := by
    have := (differentiable_riemannZeta₁.differentiableOn (s := Set.univ)).deriv isOpen_univ
    exact fun z => (this z (Set.mem_univ z)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  have hVd : DifferentiableOn ℂ Vc U := Vc_differentiableOn.mono (fun s hs => lt_trans hθ'0 hs)
  have hkey : ∀ s : ℂ, 1 < s.re → G s * riemannZeta₁ s = Vc s * deriv riemannZeta₁ s := by
    intro s hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    have hz : riemannZeta₁ s ≠ 0 := by
      intro h; apply riemannZeta_ne_zero_of_one_le_re hs.le
      rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
    have h := mellin_fLan_eq_Rhat (θ := θ) hY s hs (by linarith)
    unfold Rhat at h
    have e : G s = Vc s * (deriv riemannZeta₁ s / riemannZeta₁ s) := by
      simp only [hG, hMn, hbd]; linear_combination h
    rw [e]; field_simp
  have hEq : EqOn (fun s => G s * riemannZeta₁ s) (fun s => Vc s * deriv riemannZeta₁ s) U := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hGd.mul hZd.differentiableOn).analyticOnNhd hUo)
      ((hVd.mul hdZ.differentiableOn).analyticOnNhd hUo) (convex_halfSpace_re_gt θ').isPreconnected
      (z₀ := 2) (by show θ' < (2:ℂ).re; simp; linarith)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {b : ℂ | (1:ℝ) < b.re} by norm_num)] with s hs using hkey s hs
  intro ρ hρ hzero
  have hnl : ¬ (∀ᶠ z in 𝓝 ρ, riemannZeta₁ z = 0) := by
    intro h
    have := ((hZd.differentiableOn (s := Set.univ)).analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) h
    exact Z1_two_ne_zero (this (Set.mem_univ 2))
  obtain ⟨n, g, hga, hg0, hfe⟩ := (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff (hZd.analyticAt ρ)).mpr hnl
  have hn : n ≠ 0 := by
    intro hn; subst hn
    have := hfe.self_of_nhds; simp at this
    exact hg0 (by rw [← this]; exact hzero)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hfe' : riemannZeta₁ =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m + 1) * g z := by
    filter_upwards [hfe] with z hz; simpa [smul_eq_mul] using hz
  have hder : ∀ᶠ z in 𝓝 ρ, deriv riemannZeta₁ z
      = ((m:ℂ) + 1) * (z - ρ) ^ m * g z + (z - ρ) ^ (m + 1) * deriv g z := by
    have hd := Filter.EventuallyEq.deriv hfe'
    filter_upwards [hd, hga.eventually_analyticAt] with z hz hgz
    rw [hz]
    have h1 : HasDerivAt (fun z => (z - ρ) ^ (m + 1)) (((m:ℂ) + 1) * (z - ρ) ^ m) z := by
      convert ((hasDerivAt_id z).sub_const ρ).pow (m + 1) using 1
      · funext y; simp [Pi.pow_apply]
      · simp
    have := h1.mul hgz.differentiableAt.hasDerivAt
    exact this.deriv
  have hE : ∀ᶠ z in 𝓝[≠] ρ, G z * (z - ρ) * g z - Vc z * (((m:ℂ) + 1) * g z + (z - ρ) * deriv g z) = 0 := by
    have hU' : ∀ᶠ z in 𝓝 ρ, z ∈ U := hUo.mem_nhds hρ
    filter_upwards [nhdsWithin_le_nhds (hfe'.and (hder.and hU')), self_mem_nhdsWithin] with z hz3 hz
    obtain ⟨h1, h2, h3⟩ := hz3
    have hq := hEq h3
    simp only at hq
    rw [h1, h2] at hq
    have hzr : (z - ρ) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    apply mul_left_cancel₀ hzr
    linear_combination hq
  have hcont : ContinuousAt (fun z => G z * (z - ρ) * g z - Vc z * (((m:ℂ) + 1) * g z + (z - ρ) * deriv g z)) ρ := by
    have hGc := (hGd.differentiableAt (hUo.mem_nhds hρ)).continuousAt
    have hVc := (hVd.differentiableAt (hUo.mem_nhds hρ)).continuousAt
    have hgc := hga.continuousAt
    have hg'c := hga.deriv.continuousAt
    exact ((hGc.mul (continuousAt_id.sub continuousAt_const)).mul hgc).sub
      (hVc.mul ((continuousAt_const.mul hgc).add ((continuousAt_id.sub continuousAt_const).mul hg'c)))
  have hval : G ρ * (ρ - ρ) * g ρ - Vc ρ * (((m:ℂ) + 1) * g ρ + (ρ - ρ) * deriv g ρ) = 0 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hE.mono fun z hz => hz.symm))
  have h0 : Vc ρ * (((m:ℂ) + 1) * g ρ) = 0 := by rw [sub_self] at hval; linear_combination -hval
  rcases mul_eq_zero.mp h0 with h | h
  · exact Vc_ne_zero (by linarith : 0 < ρ.re) h
  · rcases mul_eq_zero.mp h with h' | h'
    · have : ((m:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact this h'
    · exact hg0 h'



namespace Q4A
open Complex Real

/-- Q4a: reduction of Mathlib's RiemannHypothesis to "no zeros in 1/2 < Re s < 1"
(functional equation riemannZeta_one_sub + Mathlib nonvanishing on Re s ≥ 1). -/
theorem rh_of_no_zeros_strip
    (h : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  have hR : ∀ s : ℂ, 1/2 < s.re → riemannZeta s ≠ 0 := fun s hs => by
    by_cases h1 : s.re < 1
    · exact h s hs h1
    · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1)
  intro s hz htriv _hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set t := 1 - s with ht
    have htre : 1/2 < t.re := by simp [ht]; linarith
    have htpos : 0 < t.re := by linarith
    have ht_nat : ∀ n : ℕ, t ≠ -n := by
      intro n hn; have := congrArg Complex.re hn; simp at this
      linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hz; norm_num at hz
    have ht1 : t ≠ 1 := by
      intro h1; apply hs0; rw [ht] at h1; linear_combination -h1
    have hfe := riemannZeta_one_sub ht_nat ht1
    rw [show 1 - t = s by rw [ht]; ring, hz] at hfe
    have h2 : (2:ℂ) * (2 * π) ^ (-t) ≠ 0 := by
      apply mul_ne_zero two_ne_zero
      intro h0; rw [Complex.cpow_eq_zero_iff] at h0
      exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) h0.1
    have hcos : cos (π * t / 2) = 0 := by
      rcases mul_eq_zero.mp hfe.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h h2
          · exact absurd h (Complex.Gamma_ne_zero_of_re_pos htpos)
        · exact h
      · exact absurd h (hR t htre)
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have htk : t = 2 * k + 1 := by
      apply mul_left_cancel₀ hpi; linear_combination 2 * hk
    have hs' : s = -2 * k := by rw [ht] at htk; linear_combination -htk
    have hkre : (1/2:ℝ) < 2 * k + 1 := by
      have := htre; rw [htk] at this; simpa using this
    have hk1 : (-1:ℤ) < k := by
      have : ((-1:ℤ):ℝ) < k := by push_cast; linarith
      exact_mod_cast this
    rcases (show k = 0 ∨ 1 ≤ k by omega) with h0 | h1
    · apply hs0; rw [hs', h0]; simp
    · apply htriv
      refine ⟨(k-1).toNat, ?_⟩
      have e : (((k-1).toNat : ℤ) : ℂ) = (k:ℂ) - 1 := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      rw [hs']
      have e2 : (((k-1).toNat : ℕ) : ℂ) = (((k-1).toNat : ℤ) : ℂ) := by push_cast; rfl
      rw [e2, e]; ring
  · exact hR s hgt hz


end Q4A

/-- Q4d-5 / Q4 COMPLETE: formal synthesis theorem (i). Proposition G (one-sided bound
B(X) ≤ C √X (log 2X)^a for X ≥ X0, a ≥ 0) implies Mathlib's RiemannHypothesis. -/
theorem G_implies_RH {C a X0 : ℝ} (hG : PropG C a X0) (ha : 0 ≤ a) : RiemannHypothesis := by
  apply Q4A.rh_of_no_zeros_strip
  intro s hs1 hs2
  set θ : ℝ := 1/2 + (s.re - 1/2)/3 with hθ
  set θ' : ℝ := 1/2 + 2 * (s.re - 1/2)/3 with hθ'
  obtain ⟨Y, hY1, -, hY⟩ := G_eventually_le hG ha (show 1/2 < θ by linarith)
  have hB : ∀ x, Y + 1 ≤ x → Bfun x ≤ x ^ θ := fun x hx => hY x (by linarith)
  have hz := Z1_ne_zero_right (Y := Y + 1) (θ := θ) (θ' := θ') (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hB s (by linarith)
  have hs1' : s ≠ 1 := by intro h; rw [h] at hs2; simp at hs2
  rw [riemannZeta_eq_inv_sub_mul hs1']
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1')) hz



/-! ## Q28a: averaged B (B1) — definition and lower bound -/
noncomputable def B1 (x : ℝ) : ℝ := ∫ t in (1:ℝ)..x, Bfun t

lemma Bfun_intervalIntegrable {x : ℝ} (hx : 1 ≤ x) : IntervalIntegrable Bfun MeasureTheory.volume 1 x := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h; exact IntervalIntegrable.refl
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (Bfun_integrableOn_Ioc h)

lemma B1_lower {x : ℝ} (hx : 1 ≤ x) : -(3/8) * (x ^ 2 - 1) ≤ B1 x := by
  unfold B1
  have hmono : ∫ t in (1:ℝ)..x, (-(3/4) * t) ≤ ∫ t in (1:ℝ)..x, Bfun t :=
    intervalIntegral.integral_mono_on hx (by apply Continuous.intervalIntegrable; fun_prop)
      (Bfun_intervalIntegrable hx) (fun t _ => Bfun_lower t)
  have hcalc : ∫ t in (1:ℝ)..x, (-(3/4) * t) = -(3/8) * (x ^ 2 - 1) := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith




/-! ## Q28b: Mellin transform of B1 -/
section Q28b
open MeasureTheory Set

noncomputable def FB1 (s : ℂ) (p : ℝ × ℝ) : ℂ :=
  Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q : ℝ × ℝ => (Bfun q.2 : ℂ) * ((q.1:ℝ):ℂ) ^ (-s - 1)) p

lemma FB1_measurable (s : ℂ) : Measurable (FB1 s) := by
  unfold FB1
  refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
  refine Measurable.mul ?_ ?_
  · exact Complex.measurable_ofReal.comp (Bfun_measurable.comp measurable_snd)
  · exact (Complex.measurable_ofReal.comp measurable_fst).pow_const _

lemma cpow_tail (s : ℂ) (hs : 0 < s.re) {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi t, ((x:ℝ):ℂ) ^ (-s - 1) = (t:ℂ) ^ (-s) / s := by
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) ht]
  have : -s - 1 + 1 = -s := by ring
  rw [this]; field_simp

lemma norm_cpow_tail (σ : ℝ) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi t, ‖((x:ℝ):ℂ) ^ (-(σ:ℂ) - 1)‖ = t ^ (-σ) / σ := by
  have h : ∀ x ∈ Ioi t, ‖((x:ℝ):ℂ) ^ (-(σ:ℂ) - 1)‖ = x ^ (-σ - 1) := by
    intro x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (ht.trans hx)]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_Ioi_rpow_of_lt (by linarith) ht]
  have : -σ - 1 + 1 = -σ := by ring
  rw [this]; field_simp

end Q28b


section Q28b2
open MeasureTheory Set

lemma norm_cpow_tail' (s : ℂ) (hs : 0 < s.re) {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi t, ‖((x:ℝ):ℂ) ^ (-s - 1)‖ = t ^ (-s.re) / s.re := by
  have h : ∀ x ∈ Ioi t, ‖((x:ℝ):ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
    intro x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (ht.trans hx)]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_Ioi_rpow_of_lt (by linarith) ht]
  have : -s.re - 1 + 1 = -s.re := by ring
  rw [this]; field_simp

lemma FB1_slice (s : ℂ) (t : ℝ) :
    (fun x => FB1 s (x, t)) = (Ici t).indicator (fun x : ℝ => (Bfun t : ℂ) * ((x:ℝ):ℂ) ^ (-s - 1)) := by
  funext x
  unfold FB1
  by_cases h : t ≤ x
  · rw [Set.indicator_of_mem (show (x, t) ∈ {q : ℝ × ℝ | q.2 ≤ q.1} from h),
        Set.indicator_of_mem (show x ∈ Ici t from h)]
  · rw [Set.indicator_of_notMem (show (x, t) ∉ {q : ℝ × ℝ | q.2 ≤ q.1} from h),
        Set.indicator_of_notMem (show x ∉ Ici t from h)]

lemma FB1_slice_integrable (s : ℂ) (hs : 0 < s.re) (t : ℝ) :
    Integrable (fun x => FB1 s (x, t)) (volume.restrict (Ioi 1)) := by
  rw [FB1_slice]
  refine Integrable.indicator ?_ measurableSet_Ici
  exact (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos).const_mul _

lemma FB1_slice_norm (s : ℂ) (hs : 0 < s.re) {t : ℝ} (ht : 1 < t) :
    ∫ x in Ioi 1, ‖FB1 s (x, t)‖ = ‖(Bfun t : ℂ)‖ * (t ^ (-s.re) / s.re) := by
  simp_rw [show ∀ x, FB1 s (x, t) = (Ici t).indicator (fun x : ℝ => (Bfun t : ℂ) * ((x:ℝ):ℂ) ^ (-s - 1)) x
    from fun x => congrFun (FB1_slice s t) x]
  have e : (fun x => ‖(Ici t).indicator (fun x : ℝ => (Bfun t : ℂ) * ((x:ℝ):ℂ) ^ (-s - 1)) x‖)
      = (Ici t).indicator (fun x : ℝ => ‖(Bfun t : ℂ)‖ * ‖((x:ℝ):ℂ) ^ (-s - 1)‖) := by
    funext x; by_cases h : x ∈ Ici t
    · simp [Set.indicator_of_mem h, norm_mul]
    · simp [Set.indicator_of_notMem h]
  rw [e, MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    show Ici t ∩ Ioi 1 = Ici t from Set.inter_eq_left.mpr (fun x hx => lt_of_lt_of_le ht hx),
    integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul, norm_cpow_tail' s hs (by linarith)]

lemma FB1_integrable (s : ℂ) (hs : 2 < s.re) :
    Integrable (FB1 s) ((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict (Ioi (1:ℝ)))) := by
  have hs0 : 0 < s.re := by linarith
  rw [integrable_prod_iff' (FB1_measurable s).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall (fun t => FB1_slice_integrable s hs0 t), ?_⟩
  have hB := (B_mellin_integrable (s - 1) (by simp; linarith)).norm.div_const s.re
  refine hB.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht0 : (0:ℝ) < t := lt_trans one_pos ht
  beta_reduce
  rw [FB1_slice_norm s hs0 ht, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have : (-(s - 1) - 1).re = -s.re := by simp
  rw [this]; ring

end Q28b2


section Q28b3
open MeasureTheory Set

lemma FB1_tslice_eq (s : ℂ) (x : ℝ) :
    (fun t => FB1 s (x, t)) = (Iic x).indicator (fun t : ℝ => (Bfun t : ℂ) * ((x:ℝ):ℂ) ^ (-s - 1)) := by
  funext t
  unfold FB1
  by_cases h : t ≤ x
  · rw [Set.indicator_of_mem (show (x, t) ∈ {q : ℝ × ℝ | q.2 ≤ q.1} from h),
        Set.indicator_of_mem (show t ∈ Iic x from h)]
  · rw [Set.indicator_of_notMem (show (x, t) ∉ {q : ℝ × ℝ | q.2 ≤ q.1} from h),
        Set.indicator_of_notMem (show t ∉ Iic x from h)]

lemma FB1_tslice (s : ℂ) {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi 1, FB1 s (x, t) = (B1 x : ℂ) * ((x:ℝ):ℂ) ^ (-s - 1) := by
  rw [FB1_tslice_eq, MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic,
    MeasureTheory.integral_mul_const]
  congr 1
  unfold B1
  rw [intervalIntegral.integral_of_le hx.le]
  exact integral_ofReal

lemma FB1_xslice (s : ℂ) (hs : 0 < s.re) {t : ℝ} (ht : 1 < t) :
    ∫ x in Ioi 1, FB1 s (x, t) = (Bfun t : ℂ) * ((t:ℂ) ^ (-s) / s) := by
  rw [FB1_slice, MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    show Ici t ∩ Ioi 1 = Ici t from Set.inter_eq_left.mpr (fun x hx => lt_of_lt_of_le ht hx),
    integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul, cpow_tail s hs (by linarith)]

theorem B1_mellin (s : ℂ) (hs : 2 < s.re) :
    ∫ x in Ioi (1:ℝ), (B1 x : ℂ) * ((x:ℝ):ℂ) ^ (-s - 1)
      = (1 / s) * ∫ t in Ioi (1:ℝ), (Bfun t : ℂ) * ((t:ℝ):ℂ) ^ (-(s - 1) - 1) := by
  have hs0 : 0 < s.re := by linarith
  calc ∫ x in Ioi (1:ℝ), (B1 x : ℂ) * ((x:ℝ):ℂ) ^ (-s - 1)
      = ∫ x in Ioi (1:ℝ), ∫ t in Ioi (1:ℝ), FB1 s (x, t) :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => (FB1_tslice s hx).symm)
    _ = ∫ t in Ioi (1:ℝ), ∫ x in Ioi (1:ℝ), FB1 s (x, t) :=
        integral_integral_swap (FB1_integrable s hs)
    _ = ∫ t in Ioi (1:ℝ), (1 / s) * ((Bfun t : ℂ) * ((t:ℝ):ℂ) ^ (-(s - 1) - 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        rw [FB1_xslice s hs0 ht, show -(s - 1) - 1 = -s by ring]
        ring
    _ = (1 / s) * ∫ t in Ioi (1:ℝ), (Bfun t : ℂ) * ((t:ℝ):ℂ) ^ (-(s - 1) - 1) :=
        MeasureTheory.integral_const_mul _ _

end Q28b3


section Q28c1
open MeasureTheory Set

lemma B1_mellin_integrable (s : ℂ) (hs : 2 < s.re) :
    IntegrableOn (fun x : ℝ => (B1 x : ℂ) * ((x:ℝ):ℂ) ^ (-s - 1)) (Ioi 1) := by
  have h := (FB1_integrable s hs).integral_prod_left
  refine h.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  exact FB1_tslice s hx

noncomputable def fLan1 (Y θ : ℝ) (x : ℝ) : ℝ := if Y ≤ x then x ^ θ - B1 x else 0

lemma fLan1_nonneg {Y θ : ℝ} (hY : ∀ x, Y ≤ x → B1 x ≤ x ^ θ) (x : ℝ) : 0 ≤ fLan1 Y θ x := by
  unfold fLan1; split_ifs with h
  · linarith [hY x h]
  · exact le_rfl

lemma fLan1_le {Y θ : ℝ} (hY : 1 ≤ Y) (hθ : θ ≤ 2) {x : ℝ} (hx : 1 ≤ x) : fLan1 Y θ x ≤ 11/8 * x ^ 2 := by
  unfold fLan1; split_ifs with h
  · have h1 : x ^ θ ≤ x ^ 2 := by
      calc x ^ θ ≤ x ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hθ
        _ = x ^ 2 := by norm_cast
    have := B1_lower hx
    nlinarith
  · positivity

theorem mellin_fLan1 {Y θ : ℝ} (hY : 1 < Y) (s : ℂ) (hs : 2 < s.re) (hθ : θ < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (fLan1 Y θ x : ℂ) * (x:ℂ) ^ (-s - 1)
      = -(Y:ℂ) ^ ((θ:ℂ) - s) / ((θ:ℂ) - s)
        - (1 / s) * (-(deriv riemannZeta (s - 1) / riemannZeta (s - 1)) * Vc (s - 1) - (3/4) / (s - 1 - 1))
        + ∫ x in Set.Ioc (1:ℝ) Y, (B1 x : ℂ) * (x:ℂ) ^ (-s - 1) := by
  set g1 : ℝ → ℂ := fun x => (x:ℂ) ^ ((θ:ℂ) - s - 1) with hg1
  set g2 : ℝ → ℂ := fun x => (B1 x : ℂ) * (x:ℂ) ^ (-s - 1) with hg2
  have hY0 : (0:ℝ) < Y := by linarith
  have hpt : Set.EqOn (fun x : ℝ => (fLan1 Y θ x : ℂ) * (x:ℂ) ^ (-s - 1))
      ((Set.Ici Y).indicator (fun x => g1 x - g2 x)) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    by_cases hxY : Y ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici Y from hxY)]
      simp only [fLan1, if_pos hxY, hg1, hg2]
      push_cast
      rw [Complex.ofReal_cpow hx0.le, sub_mul, ← Complex.cpow_add _ _ hxc]
      congr 2; ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici Y from hxY)]
      simp [fLan1, if_neg hxY]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ici]
  have hset : Set.Ioi (1:ℝ) ∩ Set.Ici Y = Set.Ici Y := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  rw [hset, integral_Ici_eq_integral_Ioi]
  have hi1 : IntegrableOn g1 (Set.Ioi Y) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hY0
  have hi2 : IntegrableOn g2 (Set.Ioi Y) :=
    (B1_mellin_integrable s hs).mono_set (Set.Ioi_subset_Ioi hY.le)
  rw [integral_sub hi1 hi2]
  have h1 : ∫ x in Set.Ioi Y, g1 x = -(Y:ℂ) ^ ((θ:ℂ) - s) / ((θ:ℂ) - s) := by
    simp only [hg1]
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) hY0]
    congr 2 <;> ring
  have hsplit : ∫ x in Set.Ioi (1:ℝ), g2 x
      = (∫ x in Set.Ioc (1:ℝ) Y, g2 x) + ∫ x in Set.Ioi Y, g2 x := by
    rw [← setIntegral_union _ measurableSet_Ioi
      ((B1_mellin_integrable s hs).mono_set Set.Ioc_subset_Ioi_self) hi2,
      Set.Ioc_union_Ioi_eq_Ioi hY.le]
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.mpr hx')
  have hB : ∫ x in Set.Ioi (1:ℝ), g2 x
      = (1 / s) * (-(deriv riemannZeta (s - 1) / riemannZeta (s - 1)) * Vc (s - 1) - (3/4) / (s - 1 - 1)) := by
    simp only [hg2]
    rw [B1_mellin s hs, mellin_B (s - 1) (by simp; linarith)]
  rw [h1]
  linear_combination (-1 : ℂ) * hB + hsplit

end Q28c1


section Q28c2
open MeasureTheory Set

lemma Bfun_eq_of_le_one {t : ℝ} (ht : t ≤ 1) : Bfun t = -(3/4) * t := by
  unfold Bfun
  have h0 : ∀ n : ℕ, Λ n * vk ((n:ℝ) / t) = 0 := by
    intro n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · rcases le_or_gt t 0 with ht0 | ht0
      · rw [vk_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht0), mul_zero]
      · have : (2:ℝ) ≤ (n:ℝ) / t := by
          rw [le_div_iff₀ ht0]
          have : (2:ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        rw [vk_eq_zero_of_ge this, mul_zero]
  simp only [h0, tsum_zero]; ring

lemma Bfun_intervalIntegrable_all (a b : ℝ) : IntervalIntegrable Bfun volume a b := by
  rw [intervalIntegrable_iff]
  have hsub : Set.uIoc a b ⊆ Ioc (min (min a b) 0) 1 ∪ Ioc 1 (max (max a b) 2) := by
    intro x hx
    rw [Set.mem_uIoc] at hx
    by_cases h1 : x ≤ 1
    · left; constructor
      · rcases hx with h | h <;> [exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) h.1);
          exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) h.1)]
      · exact h1
    · right; constructor
      · linarith
      · rcases hx with h | h <;> [exact le_trans h.2 (le_trans (le_max_right a b) (le_max_left _ _));
          exact le_trans h.2 (le_trans (le_max_left a b) (le_max_left _ _))]
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · have hc : IntegrableOn (fun t : ℝ => -(3/4) * t) (Ioc (min (min a b) 0) 1) :=
      (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hc.congr_fun (fun t ht => (Bfun_eq_of_le_one ht.2).symm) measurableSet_Ioc
  · exact Bfun_integrableOn_Ioc (by linarith [le_max_right (max a b) 2])

lemma B1_continuous : Continuous B1 := by
  unfold B1
  exact intervalIntegral.continuous_primitive Bfun_intervalIntegrable_all 1

lemma fLan1_measurable (Y θ : ℝ) : Measurable (fLan1 Y θ) := by
  unfold fLan1
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_id.pow_const θ).sub B1_continuous.measurable

lemma B1_integrableOn_Ioc {Y : ℝ} : IntegrableOn B1 (Ioc (1:ℝ) Y) :=
  B1_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self

end Q28c2


section Q28c2b
open MeasureTheory Set

noncomputable def Rhat1 (Y θ : ℝ) (s : ℂ) : ℂ :=
  -((Y:ℂ) ^ ((θ:ℂ) - s)) / ((θ:ℂ) - s)
    + (1 / s) * (Vc (s - 1) * (deriv riemannZeta₁ (s - 1) / riemannZeta₁ (s - 1)) - dslope Vc 1 (s - 1))
    + Ifin B1 Y s

theorem Rhat1_differentiableOn {Y θ : ℝ} (hY : 1 < Y) {U : Set ℂ} (hU1 : U ⊆ {s : ℂ | 1 < s.re})
    (hUθ : ∀ s ∈ U, s ≠ (θ:ℂ)) (hUz : ∀ s ∈ U, riemannZeta₁ (s - 1) ≠ 0) :
    DifferentiableOn ℂ (Rhat1 Y θ) U := by
  have hsh : DifferentiableOn ℂ (fun s : ℂ => s - 1) U := (differentiable_id.sub_const 1).differentiableOn
  have hm0 : MapsTo (fun s : ℂ => s - 1) U {w : ℂ | 0 < w.re} := by
    intro s hs; have := hU1 hs; simp only [mem_setOf_eq, Complex.sub_re, Complex.one_re] at this ⊢; linarith
  have hmz : MapsTo (fun s : ℂ => s - 1) U {w : ℂ | riemannZeta₁ w ≠ 0} := fun s hs => hUz s hs
  have h1 := (bdry_differentiableOn Y θ (by linarith)).mono (fun s hs => hUθ s hs)
  have hV := Vc_differentiableOn.comp hsh hm0
  have hL := (logderiv_Z1_differentiableOn (U := {w : ℂ | riemannZeta₁ w ≠ 0}) (fun w hw => hw)).comp hsh hmz
  have hD := dslope_Vc_differentiableOn.comp hsh hm0
  have hinv : DifferentiableOn ℂ (fun s : ℂ => 1 / s) U := by
    refine (differentiableOn_const _).div differentiableOn_id (fun s hs => ?_)
    intro h; have := hU1 hs; rw [h] at this; simp at this; linarith
  have h4 := (Ifin_differentiable B1_continuous.measurable hY B1_integrableOn_Ioc).differentiableOn (s := U)
  exact (h1.add (hinv.mul ((hV.mul hL).sub hD))).add h4

theorem mellin_fLan1_eq_Rhat1 {Y θ : ℝ} (hY : 1 < Y) (s : ℂ) (hs : 2 < s.re) (hθ : θ < s.re) :
    ∫ x in Ioi (1:ℝ), (fLan1 Y θ x : ℂ) * (x:ℂ) ^ (-s - 1) = Rhat1 Y θ s := by
  have hw : 1 < (s - 1).re := by simp; linarith
  have hs1 : s - 1 ≠ 1 := by intro h; rw [h] at hw; simp at hw
  have hz : riemannZeta₁ (s - 1) ≠ 0 := by
    intro h; apply riemannZeta_ne_zero_of_one_le_re hw.le
    rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
  have hsp := logderiv_split hs1 hz
  rw [mellin_fLan1 hY s hs hθ]
  unfold Rhat1 Ifin
  linear_combination (1 / s) * hsp

end Q28c2b


section Q28c3a
open MeasureTheory Set Filter

theorem fLan1_converges {Y θ θ' : ℝ} (hY : 1 < Y) (hθ1 : 1 < θ) (hθ2 : θ < 2) (hθθ' : θ < θ')
    (hB : ∀ x, Y ≤ x → B1 x ≤ x ^ θ) :
    ∀ σ : ℝ, θ' < σ → IntegrableOn (fun x : ℝ => fLan1 Y θ x * x ^ (-σ - 1)) (Ioi 1) := by
  have hθ'0 : 0 < θ' - 1 := by linarith
  obtain ⟨δ, hδ, hz⟩ := B.Z1_zero_free_strip hθ'0
  have hconv : ∀ σ : ℝ, 2 < σ → IntegrableOn (fun x : ℝ => fLan1 Y θ x * x ^ (-σ - 1)) (Ioi 1) := by
    intro σ hσ
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := 1 - σ) (by linarith) one_pos).const_mul (11/8))
      ((fLan1_measurable Y θ).mul (by fun_prop)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx1 : (1:ℝ) < x := hx
    have hx0 : (0:ℝ) < x := by linarith
    have hfn := fLan1_nonneg hB x
    rw [Real.norm_of_nonneg (mul_nonneg hfn (Real.rpow_nonneg hx0.le _))]
    have e : x ^ 2 * x ^ (-σ - 1) = x ^ (1 - σ) := by
      rw [show x ^ 2 = x ^ (2:ℝ) by norm_cast, ← Real.rpow_add hx0]; ring_nf
    calc fLan1 Y θ x * x ^ (-σ - 1) ≤ (11/8 * x ^ 2) * x ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right (fLan1_le hY.le hθ2.le hx1.le) (Real.rpow_nonneg hx0.le _)
      _ = 11/8 * x ^ (1 - σ) := by rw [← e]; ring
  refine A.landau_mellin_strip (fun x _ => fLan1_nonneg hB x) (fLan1_measurable Y θ) (σ0 := 2) hδ hconv
    (F := Rhat1 Y θ) ?_ ?_
  · apply Rhat1_differentiableOn hY
    · intro s hs; show (1:ℝ) < s.re; linarith [hs.1]
    · intro s hs h; have := hs.1; rw [h] at this; simp at this; linarith
    · intro s hs
      apply hz (s - 1)
      · simp; linarith [hs.1]
      · simpa using hs.2
  · intro s hs _
    exact (mellin_fLan1_eq_Rhat1 hY s hs (by linarith)).symm

end Q28c3a



section Q28c3b
open MeasureTheory Set Filter Topology

theorem Z1_ne_zero_right1 {Y θ θ' : ℝ} (hY : 1 < Y) (hθ1 : 1 < θ) (hθ2 : θ < 2) (hθθ' : θ < θ')
    (hB : ∀ x, Y ≤ x → B1 x ≤ x ^ θ) : ∀ ρ : ℂ, θ' - 1 < ρ.re → riemannZeta₁ ρ ≠ 0 := by
  have hθ'0 : 0 < θ' - 1 := by linarith
  have hconv := fLan1_converges hY hθ1 hθ2 hθθ' hB
  set Mn : ℂ → ℂ := fun z => ∫ x in Ioi (1:ℝ), (fLan1 Y θ x : ℂ) * (x:ℂ) ^ (-z - 1) with hMn
  set bd : ℂ → ℂ := fun s => -((Y:ℂ) ^ ((θ:ℂ) - s)) / ((θ:ℂ) - s) with hbd
  set G : ℂ → ℂ := fun w => (w + 1) * (Mn - bd - Ifin B1 Y) (w + 1) + dslope Vc 1 w with hG
  set U : Set ℂ := {s | θ' - 1 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hGd : DifferentiableOn ℂ G U := by
    intro w hw
    have hw' : θ' - 1 < w.re := hw
    apply DifferentiableAt.differentiableWithinAt
    have hsr : (w + 1).re = w.re + 1 := by simp
    have hsh : DifferentiableAt ℂ (fun w : ℂ => w + 1) w := differentiableAt_id.add_const 1
    have h1 : DifferentiableAt ℂ Mn (w + 1) := by
      have hσ := hconv ((θ' + (w + 1).re) / 2) (by linarith)
      exact (A.mellin_hasDerivAt_of_integrable (fun x _ => fLan1_nonneg hB x) (fLan1_measurable Y θ) hσ
        (by linarith)).differentiableAt
    have hsθ : w + 1 ≠ (θ:ℂ) := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : DifferentiableAt ℂ bd (w + 1) :=
      (bdry_differentiableOn Y θ (by linarith) (w + 1) hsθ).differentiableAt (isOpen_compl_singleton.mem_nhds hsθ)
    have hw0 : 0 < w.re := by linarith
    have h3 : DifferentiableAt ℂ (dslope Vc 1) w :=
      (dslope_Vc_differentiableOn w hw0).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw0)
    have h4 : DifferentiableAt ℂ (Ifin B1 Y) (w + 1) :=
      Ifin_differentiable B1_continuous.measurable hY B1_integrableOn_Ioc (w + 1)
    have hc : DifferentiableAt ℂ (fun w : ℂ => (Mn - bd - Ifin B1 Y) (w + 1)) w :=
      DifferentiableAt.comp (g := Mn - bd - Ifin B1 Y) w ((h1.sub h2).sub h4) hsh
    exact (hsh.mul hc).add h3
  have hZd : Differentiable ℂ riemannZeta₁ := differentiable_riemannZeta₁
  have hdZ : Differentiable ℂ (deriv riemannZeta₁) := by
    have := (differentiable_riemannZeta₁.differentiableOn (s := Set.univ)).deriv isOpen_univ
    exact fun z => (this z (Set.mem_univ z)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  have hVd : DifferentiableOn ℂ Vc U := Vc_differentiableOn.mono (fun s hs => lt_trans hθ'0 hs)
  have hkey : ∀ w : ℂ, 1 < w.re → G w * riemannZeta₁ w = Vc w * deriv riemannZeta₁ w := by
    intro w hw
    have hw1 : w ≠ 1 := by intro h; rw [h] at hw; simp at hw
    have hz : riemannZeta₁ w ≠ 0 := by
      intro h; apply riemannZeta_ne_zero_of_one_le_re hw.le
      rw [riemannZeta_eq_inv_sub_mul hw1, h, mul_zero]
    have hs2 : 2 < (w + 1).re := by simp; linarith
    have h := mellin_fLan1_eq_Rhat1 (θ := θ) hY (w + 1) hs2 (by simp; linarith)
    unfold Rhat1 at h
    rw [show w + 1 - 1 = w by ring] at h
    have hs0 : w + 1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have e : G w = Vc w * (deriv riemannZeta₁ w / riemannZeta₁ w) := by
      simp only [hG, Pi.sub_apply, hMn, hbd]; rw [h]; field_simp; ring
    rw [e]; field_simp
  have hEq : EqOn (fun s => G s * riemannZeta₁ s) (fun s => Vc s * deriv riemannZeta₁ s) U := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hGd.mul hZd.differentiableOn).analyticOnNhd hUo)
      ((hVd.mul hdZ.differentiableOn).analyticOnNhd hUo) (convex_halfSpace_re_gt (θ' - 1)).isPreconnected
      (z₀ := (θ':ℂ) + 1) (by show θ' - 1 < ((θ':ℂ) + 1).re; simp; linarith)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show ((θ':ℂ) + 1) ∈ {b : ℂ | (1:ℝ) < b.re} by simp; linarith)] with s hs using hkey s hs
  intro ρ hρ hzero
  have hnl : ¬ (∀ᶠ z in 𝓝 ρ, riemannZeta₁ z = 0) := by
    intro h
    have := ((hZd.differentiableOn (s := Set.univ)).analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) h
    exact Z1_two_ne_zero (this (Set.mem_univ 2))
  obtain ⟨n, g, hga, hg0, hfe⟩ := (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff (hZd.analyticAt ρ)).mpr hnl
  have hn : n ≠ 0 := by
    intro hn; subst hn
    have := hfe.self_of_nhds; simp at this
    exact hg0 (by rw [← this]; exact hzero)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hfe' : riemannZeta₁ =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m + 1) * g z := by
    filter_upwards [hfe] with z hz; simpa [smul_eq_mul] using hz
  have hder : ∀ᶠ z in 𝓝 ρ, deriv riemannZeta₁ z
      = ((m:ℂ) + 1) * (z - ρ) ^ m * g z + (z - ρ) ^ (m + 1) * deriv g z := by
    have hd := Filter.EventuallyEq.deriv hfe'
    filter_upwards [hd, hga.eventually_analyticAt] with z hz hgz
    rw [hz]
    have h1 : HasDerivAt (fun z => (z - ρ) ^ (m + 1)) (((m:ℂ) + 1) * (z - ρ) ^ m) z := by
      convert ((hasDerivAt_id z).sub_const ρ).pow (m + 1) using 1
      · funext y; simp [Pi.pow_apply]
      · simp
    have := h1.mul hgz.differentiableAt.hasDerivAt
    exact this.deriv
  have hE : ∀ᶠ z in 𝓝[≠] ρ, G z * (z - ρ) * g z - Vc z * (((m:ℂ) + 1) * g z + (z - ρ) * deriv g z) = 0 := by
    have hU' : ∀ᶠ z in 𝓝 ρ, z ∈ U := hUo.mem_nhds hρ
    filter_upwards [nhdsWithin_le_nhds (hfe'.and (hder.and hU')), self_mem_nhdsWithin] with z hz3 hz
    obtain ⟨h1, h2, h3⟩ := hz3
    have hq := hEq h3
    simp only at hq
    rw [h1, h2] at hq
    have hzr : (z - ρ) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    apply mul_left_cancel₀ hzr
    linear_combination hq
  have hcont : ContinuousAt (fun z => G z * (z - ρ) * g z - Vc z * (((m:ℂ) + 1) * g z + (z - ρ) * deriv g z)) ρ := by
    have hGc := (hGd.differentiableAt (hUo.mem_nhds hρ)).continuousAt
    have hVc := (hVd.differentiableAt (hUo.mem_nhds hρ)).continuousAt
    have hgc := hga.continuousAt
    have hg'c := hga.deriv.continuousAt
    exact ((hGc.mul (continuousAt_id.sub continuousAt_const)).mul hgc).sub
      (hVc.mul ((continuousAt_const.mul hgc).add ((continuousAt_id.sub continuousAt_const).mul hg'c)))
  have hval : G ρ * (ρ - ρ) * g ρ - Vc ρ * (((m:ℂ) + 1) * g ρ + (ρ - ρ) * deriv g ρ) = 0 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hE.mono fun z hz => hz.symm))
  have h0 : Vc ρ * (((m:ℂ) + 1) * g ρ) = 0 := by rw [sub_self] at hval; linear_combination -hval
  rcases mul_eq_zero.mp h0 with h | h
  · exact Vc_ne_zero (by linarith : 0 < ρ.re) h
  · rcases mul_eq_zero.mp h with h' | h'
    · have : ((m:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact this h'
    · exact hg0 h'

end Q28c3b



section Q28c3c
open MeasureTheory Set Filter

/-- averaged G: B1(x) ≤ C x^{3/2} (log 2x)^a for x ≥ X0 -/
def PropGavg (C a X0 : ℝ) : Prop :=
  ∀ x : ℝ, X0 ≤ x → B1 x ≤ C * x ^ ((3:ℝ)/2) * Real.log (2 * x) ^ a

theorem Gavg_eventually_le {C a X0 θ : ℝ} (hG : PropGavg C a X0) (ha : 0 ≤ a) (hθ : 3/2 < θ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ X0 ≤ Y ∧ ∀ x, Y ≤ x → B1 x ≤ x ^ θ := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (eventually_bound C a (θ - 1) ha (by linarith))
  refine ⟨max (max Y0 X0) 1, le_max_right _ _, (le_max_right _ _).trans (le_max_left _ _), fun x hx => ?_⟩
  have h1 : Y0 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have h2 : X0 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have e1 : x ^ ((3:ℝ)/2) = Real.sqrt x * x := by
    rw [Real.sqrt_eq_rpow, show ((3:ℝ)/2) = 1/2 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have e2 : x ^ θ = x ^ (θ - 1) * x := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  have hb := hY0 x h1
  calc B1 x ≤ C * x ^ ((3:ℝ)/2) * Real.log (2 * x) ^ a := hG x h2
    _ = (C * Real.sqrt x * Real.log (2 * x) ^ a) * x := by rw [e1]; ring
    _ ≤ x ^ (θ - 1) * x := mul_le_mul_of_nonneg_right hb hx0.le
    _ = x ^ θ := e2.symm

/-- Q28c-3c: averaged G ⇒ RH (paper prop:Gavg (i)). -/
theorem Gavg_implies_RH {C a X0 : ℝ} (hG : PropGavg C a X0) (ha : 0 ≤ a) : RiemannHypothesis := by
  apply Q4A.rh_of_no_zeros_strip
  intro s hs1 hs2
  set θ : ℝ := 3/2 + (s.re - 1/2)/3 with hθ
  set θ' : ℝ := 3/2 + 2 * (s.re - 1/2)/3 with hθ'
  obtain ⟨Y, hY1, -, hY⟩ := Gavg_eventually_le hG ha (show 3/2 < θ by linarith)
  have hB : ∀ x, Y + 1 ≤ x → B1 x ≤ x ^ θ := fun x hx => hY x (by linarith)
  have hz := Z1_ne_zero_right1 (Y := Y + 1) (θ := θ) (θ' := θ') (by linarith) (by linarith) (by linarith)
    (by linarith) hB s (by linarith)
  have hs1' : s ≠ 1 := by intro h; rw [h] at hs2; simp at hs2
  rw [riemannZeta_eq_inv_sub_mul hs1']
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1')) hz

end Q28c3c



section Q29
open MeasureTheory Set

/-- Q29: G ⇒ averaged G, unconditionally (so G_avg is a genuine weakening of G). -/
theorem G_implies_Gavg {C a X0 : ℝ} (hG : PropG C a X0) (ha : 0 ≤ a) :
    PropGavg (|B1 (max X0 2)| + |C|) a (max X0 2) := by
  intro x hx
  set x0 := max X0 2 with hx0def
  have hx02 : 2 ≤ x0 := le_max_right _ _
  have hX0 : X0 ≤ x0 := le_max_left _ _
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hsplit : B1 x = B1 x0 + ∫ t in x0..x, Bfun t := by
    unfold B1
    rw [intervalIntegral.integral_add_adjacent_intervals (Bfun_intervalIntegrable_all _ _)
      (Bfun_intervalIntegrable_all _ _)]
  have hlog2 : (1:ℝ) ≤ Real.log (2 * x) := by
    have h4 : Real.log 4 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  set L := Real.log (2 * x) ^ a with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hlog2 ha
  have hbound : ∀ t ∈ Icc x0 x, Bfun t ≤ |C| * Real.sqrt x * L := by
    intro t ht
    have ht2 : 2 ≤ t := le_trans hx02 ht.1
    have hlt0 : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
    have hlt : Real.log (2 * t) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith [ht.2])
    have hp : Real.log (2 * t) ^ a ≤ L := Real.rpow_le_rpow hlt0 hlt ha
    have hp0 : 0 ≤ Real.log (2 * t) ^ a := Real.rpow_nonneg hlt0 _
    have hs : Real.sqrt t ≤ Real.sqrt x := Real.sqrt_le_sqrt ht.2
    calc Bfun t ≤ C * Real.sqrt t * Real.log (2 * t) ^ a := hG t (le_trans hX0 ht.1)
      _ ≤ |C| * Real.sqrt t * Real.log (2 * t) ^ a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg t)) hp0
      _ ≤ |C| * Real.sqrt x * L := by gcongr
  have hint : ∫ t in x0..x, Bfun t ≤ ∫ t in x0..x, |C| * Real.sqrt x * L :=
    intervalIntegral.integral_mono_on hx (Bfun_intervalIntegrable_all _ _) intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have e32 : x ^ ((3:ℝ)/2) = Real.sqrt x * x := by
    rw [Real.sqrt_eq_rpow, show ((3:ℝ)/2) = 1/2 + 1 by norm_num, Real.rpow_add hxpos, Real.rpow_one]
  have hx32 : 1 ≤ x ^ ((3:ℝ)/2) := Real.one_le_rpow (by linarith) (by norm_num)
  have hP : 1 ≤ x ^ ((3:ℝ)/2) * L := by nlinarith
  have hA : B1 x0 ≤ |B1 x0| * (x ^ ((3:ℝ)/2) * L) := by
    have := abs_nonneg (B1 x0)
    nlinarith [le_abs_self (B1 x0)]
  have hB : (x - x0) * (|C| * Real.sqrt x * L) ≤ |C| * (x ^ ((3:ℝ)/2) * L) := by
    rw [e32]
    have hc : 0 ≤ |C| * Real.sqrt x * L := by
      have := abs_nonneg C; have := Real.sqrt_nonneg x; positivity
    nlinarith
  rw [hsplit]
  calc B1 x0 + ∫ t in x0..x, Bfun t ≤ |B1 x0| * (x ^ ((3:ℝ)/2) * L) + |C| * (x ^ ((3:ℝ)/2) * L) := by
        linarith
    _ = (|B1 x0| + |C|) * x ^ ((3:ℝ)/2) * L := by ring

end Q29



section Q30
open Filter

/-- Q30: a one-sided power-saving bound B(x) ≤ C x^θ (0<θ<1) gives a zero-free half-plane Re s > θ,
with no zero-location input (corollary of Z1_ne_zero_right). -/
theorem Gtheta_zero_free {C θ X0 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hB : ∀ x : ℝ, X0 ≤ x → Bfun x ≤ C * x ^ θ) :
    ∀ ρ : ℂ, θ < ρ.re → riemannZeta ρ ≠ 0 := by
  intro ρ hρ
  by_cases h1 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  push_neg at h1
  set r := ρ.re with hr
  set θ1 : ℝ := θ + (r - θ) / 3 with hθ1d
  set θ' : ℝ := θ + 2 * (r - θ) / 3 with hθ'd
  have hev : ∀ᶠ x in atTop, C ≤ x ^ (θ1 - θ) :=
    (tendsto_rpow_atTop (by linarith : 0 < θ1 - θ)).eventually_ge_atTop C
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hev
  set Y : ℝ := max (max Y0 X0) 2 with hYd
  have hY : ∀ x, Y ≤ x → Bfun x ≤ x ^ θ1 := by
    intro x hx
    have hxY0 : Y0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hxX0 : X0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx0 : 0 < x := by linarith [le_trans (le_max_right _ _) hx]
    have e : x ^ θ1 = x ^ (θ1 - θ) * x ^ θ := by rw [← Real.rpow_add hx0]; ring_nf
    rw [e]
    exact (hB x hxX0).trans (mul_le_mul_of_nonneg_right (hY0 x hxY0) (Real.rpow_nonneg hx0.le _))
  have hY1 : 1 < Y := by have := le_max_right (max Y0 X0) 2; linarith
  have hz := Z1_ne_zero_right (Y := Y) (θ := θ1) (θ' := θ') hY1 (by linarith) (by linarith) (by linarith)
    (by linarith) hY ρ (by linarith)
  have hs1 : ρ ≠ 1 := by
    intro h
    have h' : ρ.re = 1 := by rw [h]; simp
    linarith
  rw [riemannZeta_eq_inv_sub_mul hs1]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1)) hz

end Q30



section Q31a
open Finset

/-- ramp sums: for 0 ≤ c and ⌊c⌋₊ ≤ N, Σ_{m<N} max 0 (c - (m+1)) = n c - n(n+1)/2, n = ⌊c⌋₊ -/
lemma ramp_neg_sum {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : ⌊c⌋₊ ≤ N) :
    ∑ m ∈ range N, max 0 (c - ((m:ℝ) + 1)) = (⌊c⌋₊:ℝ) * c - (⌊c⌋₊:ℝ) * ((⌊c⌋₊:ℝ) + 1) / 2 := by
  set n := ⌊c⌋₊ with hn
  have hsplit : ∑ m ∈ range N, max 0 (c - ((m:ℝ) + 1)) = ∑ m ∈ range n, (c - ((m:ℝ) + 1)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hN]
    have h2 : ∑ m ∈ Ico n N, max 0 (c - ((m:ℝ) + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hm' : n ≤ m := (Finset.mem_Ico.mp hm).1
      have : c < (m:ℝ) + 1 := by
        have := Nat.lt_floor_add_one c
        have h3 : ((n:ℝ) + 1) ≤ (m:ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm'
        linarith
      exact max_eq_left (by linarith)
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m < n := Finset.mem_range.mp hm
    have : (m:ℝ) + 1 ≤ c := by
      have h1 : ((m + 1 : ℕ):ℝ) ≤ c := by
        have := Nat.floor_le hc
        have h4 : ((m + 1 : ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hm'
        linarith
      push_cast at h1; exact h1
    exact max_eq_right (by linarith)
  rw [hsplit]
  clear hsplit hN
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- full ramp sum: Σ_{m<N} max 0 ((m+1) - c) = Σ_{m<N} ((m+1) - c) + n c - n(n+1)/2 -/
lemma ramp_sum {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : ⌊c⌋₊ ≤ N) :
    ∑ m ∈ range N, max 0 (((m:ℝ) + 1) - c)
      = ∑ m ∈ range N, (((m:ℝ) + 1) - c) + ((⌊c⌋₊:ℝ) * c - (⌊c⌋₊:ℝ) * ((⌊c⌋₊:ℝ) + 1) / 2) := by
  rw [← ramp_neg_sum hc hN, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rcases le_total c ((m:ℝ) + 1) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- φ(c) = n c - n(n+1)/2 = (c² - c)/2 + f(1-f)/2, f = c - n -/
lemma floor_phi {c : ℝ} (hc : 0 ≤ c) :
    (⌊c⌋₊:ℝ) * c - (⌊c⌋₊:ℝ) * ((⌊c⌋₊:ℝ) + 1) / 2
      = (c ^ 2 - c) / 2 + (c - ⌊c⌋₊) * (1 - (c - ⌊c⌋₊)) / 2 := by ring

end Q31a



section Q31b
open Finset

lemma vk_scaled {y : ℝ} (hy : 0 < y) (t : ℝ) :
    y * vk (t / y) = max 0 (min (2 * t - y) (2 * y - t)) := by
  unfold vk
  have e1 : 2 * (t / y) - 1 = (2 * t - y) / y := by field_simp
  have e2 : 2 - t / y = (2 * y - t) / y := by field_simp
  rw [e1, e2, min_div_div_right hy.le, show (0:ℝ) = 0 / y by simp, max_div_div_right hy.le]
  field_simp
  simp

lemma vk_ramp {y : ℝ} (hy : 0 < y) (t : ℝ) :
    y * vk (t / y) = 2 * max 0 (t - y / 2) - 3 * max 0 (t - y) + max 0 (t - 2 * y) := by
  rw [vk_scaled hy]
  rcases le_total t (y / 2) with h1 | h1
  · rw [max_eq_left (le_trans (min_le_left _ _) (by linarith)), max_eq_left (by linarith : t - y / 2 ≤ 0),
      max_eq_left (by linarith : t - y ≤ 0), max_eq_left (by linarith : t - 2 * y ≤ 0)]; ring
  rcases le_total t y with h2 | h2
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith : 0 ≤ t - y / 2),
      max_eq_left (by linarith : t - y ≤ 0), max_eq_left (by linarith : t - 2 * y ≤ 0)]; ring
  rcases le_total t (2 * y) with h3 | h3
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith : 0 ≤ t - y / 2),
      max_eq_right (by linarith : 0 ≤ t - y), max_eq_left (by linarith : t - 2 * y ≤ 0)]; ring
  · rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)), max_eq_right (by linarith : 0 ≤ t - y / 2),
      max_eq_right (by linarith : 0 ≤ t - y), max_eq_right (by linarith : 0 ≤ t - 2 * y)]; ring

/-- fractional defect q(c) = f(1-f), f = c - ⌊c⌋₊ -/
noncomputable def qfr (c : ℝ) : ℝ := (c - ⌊c⌋₊) * (1 - (c - ⌊c⌋₊))

lemma floor_le_N {c : ℝ} {N : ℕ} (hc : 0 ≤ c) (h : c ≤ N) : ⌊c⌋₊ ≤ N := by
  have := Nat.floor_le hc
  exact_mod_cast (show (⌊c⌋₊:ℝ) ≤ N by linarith)

/-- Q31b: finite lattice sum, y>0, 2y ≤ N:
  y·Σ_{m<N} v((m+1)/y) = (3/4) y² + (2q(y/2) - 3q(y) + q(2y))/2 -/
theorem lattice_finite {y : ℝ} (hy : 0 < y) {N : ℕ} (hN : 2 * y ≤ N) :
    y * ∑ m ∈ range N, vk (((m:ℝ) + 1) / y)
      = 3/4 * y ^ 2 + (2 * qfr (y / 2) - 3 * qfr y + qfr (2 * y)) / 2 := by
  rw [Finset.mul_sum]
  simp_rw [vk_ramp hy]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [ramp_sum (by linarith : 0 ≤ y / 2) (floor_le_N (by linarith) (by linarith)),
    ramp_sum hy.le (floor_le_N hy.le (by linarith)),
    ramp_sum (by linarith : 0 ≤ 2 * y) (floor_le_N (by linarith) hN)]
  rw [floor_phi (by linarith : 0 ≤ y / 2), floor_phi hy.le, floor_phi (by linarith : 0 ≤ 2 * y)]
  have hlin : 2 * ∑ m ∈ range N, (((m:ℝ) + 1) - y / 2) - 3 * ∑ m ∈ range N, (((m:ℝ) + 1) - y)
      + ∑ m ∈ range N, (((m:ℝ) + 1) - 2 * y) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro m _; ring
  unfold qfr
  linear_combination hlin

end Q31b



section Q31c

noncomputable def nint (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)
noncomputable def gfun (y : ℝ) : ℝ := nint (y / 2) ^ 2 - nint y ^ 2

lemma qfr_fract {c : ℝ} (hc : 0 ≤ c) : qfr c = Int.fract c * (1 - Int.fract c) := by
  have h : (⌊c⌋₊:ℝ) = ((⌊c⌋:ℤ):ℝ) := by
    rw [← Int.natCast_floor_eq_floor hc]; norm_cast
  unfold qfr; rw [h, Int.fract]

lemma fract_two_mul_half (y : ℝ) : Int.fract y = Int.fract (2 * Int.fract (y / 2)) := by
  have e : y = 2 * Int.fract (y / 2) + ((2 * ⌊y / 2⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  conv_lhs => rw [e]
  rw [Int.fract_add_intCast]

lemma fract_four_mul_half (y : ℝ) : Int.fract (2 * y) = Int.fract (4 * Int.fract (y / 2)) := by
  have e : 2 * y = 4 * Int.fract (y / 2) + ((4 * ⌊y / 2⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [e, Int.fract_add_intCast]

lemma fract_of_bounds {x b : ℝ} (k : ℤ) (h : x - b = k) (h0 : 0 ≤ b) (h1 : b < 1) : Int.fract x = b :=
  Int.fract_eq_iff.mpr ⟨h0, h1, k, h⟩

theorem qcomb_eq_g {y : ℝ} (hy : 0 ≤ y) :
    (2 * qfr (y / 2) - 3 * qfr y + qfr (2 * y)) / 2 = gfun y := by
  rw [qfr_fract (by linarith), qfr_fract hy, qfr_fract (by linarith)]
  unfold gfun nint
  rw [fract_two_mul_half y, fract_four_mul_half y]
  set a := Int.fract (y / 2) with ha
  have ha0 : 0 ≤ a := Int.fract_nonneg _
  have ha1 : a < 1 := Int.fract_lt_one _
  rcases lt_or_ge a (1/4) with c1 | c1
  · rw [fract_of_bounds (x := 2 * a) (b := 2 * a) 0 (by simp) (by linarith) (by linarith),
      fract_of_bounds (x := 4 * a) (b := 4 * a) 0 (by simp) (by linarith) (by linarith),
      min_eq_left (by linarith : a ≤ 1 - a), min_eq_left (by linarith : 2 * a ≤ 1 - 2 * a)]; ring
  rcases lt_or_ge a (1/2) with c2 | c2
  · rw [fract_of_bounds (x := 2 * a) (b := 2 * a) 0 (by simp) (by linarith) (by linarith),
      fract_of_bounds (x := 4 * a) (b := 4 * a - 1) 1 (by simp) (by linarith) (by linarith),
      min_eq_left (by linarith : a ≤ 1 - a), min_eq_right (by linarith : 1 - 2 * a ≤ 2 * a)]; ring
  rcases lt_or_ge a (3/4) with c3 | c3
  · rw [fract_of_bounds (x := 2 * a) (b := 2 * a - 1) 1 (by simp) (by linarith) (by linarith),
      fract_of_bounds (x := 4 * a) (b := 4 * a - 2) 2 (by simp) (by linarith) (by linarith),
      min_eq_right (by linarith : 1 - a ≤ a), min_eq_left (by linarith : 2 * a - 1 ≤ 1 - (2 * a - 1))]; ring
  · rw [fract_of_bounds (x := 2 * a) (b := 2 * a - 1) 1 (by simp) (by linarith) (by linarith),
      fract_of_bounds (x := 4 * a) (b := 4 * a - 3) 3 (by simp) (by linarith) (by linarith),
      min_eq_right (by linarith : 1 - a ≤ a), min_eq_right (by linarith : 1 - (2 * a - 1) ≤ 2 * a - 1)]; ring

lemma nint_bounds (t : ℝ) : 0 ≤ nint t ∧ nint t ≤ 1/2 := by
  unfold nint
  have h0 := Int.fract_nonneg t; have h1 := Int.fract_lt_one t
  constructor
  · exact le_min h0 (by linarith)
  · rcases le_total (Int.fract t) (1/2) with h | h
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)

lemma gfun_abs_le (y : ℝ) : |gfun y| ≤ 1/4 := by
  unfold gfun
  obtain ⟨a0, a1⟩ := nint_bounds (y / 2); obtain ⟨b0, b1⟩ := nint_bounds y
  rw [abs_le]; constructor <;> nlinarith

/-- Q31c: finite lattice identity with the paper's δ = g/y -/
theorem lattice_finite_g {y : ℝ} (hy : 0 < y) {N : ℕ} (hN : 2 * y ≤ N) :
    ∑ m ∈ Finset.range N, vk (((m:ℝ) + 1) / y) = 3/4 * y + gfun y / y := by
  have h := lattice_finite hy hN
  rw [qcomb_eq_g hy.le] at h
  field_simp
  linear_combination (4:ℝ) * h

end Q31c



section Q31d

lemma vk_zero_of_ge {u : ℝ} (hu : 2 ≤ u) : vk u = 0 := by
  unfold vk; exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

/-- Q31d: lem:lattice part 1 — for y>0, Σ'_{m≥0} v(m/y) = (3/4) y + g(y)/y, and |g(y)| ≤ 1/4. -/
theorem lattice_identity {y : ℝ} (hy : 0 < y) :
    ∑' m : ℕ, vk ((m:ℝ) / y) = 3/4 * y + gfun y / y := by
  set N := ⌈2 * y⌉₊ with hNdef
  have hN : 2 * y ≤ N := Nat.le_ceil _
  have hs : ∀ m ∉ Finset.range (N + 1), vk ((m:ℝ) / y) = 0 := by
    intro m hm
    have hm' : N + 1 ≤ m := by simpa using hm
    have : (N:ℝ) + 1 ≤ m := by exact_mod_cast hm'
    apply vk_zero_of_ge
    rw [le_div_iff₀ hy]; linarith
  rw [tsum_eq_sum hs, Finset.sum_range_succ']
  have h0 : vk ((0:ℕ) / y) = 0 := by
    unfold vk; norm_num
  rw [h0, add_zero, ← lattice_finite_g hy hN]
  apply Finset.sum_congr rfl; intro m _; push_cast; ring_nf

end Q31d



section Q32b
open Finset

noncomputable def PsiW (a : ℕ → ℝ) (c : ℝ) : ℝ := ∑ m ∈ range ⌊c⌋₊, a m * (c - ((m:ℝ) + 1))

lemma ramp_sum_w (a : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : ⌊c⌋₊ ≤ N) :
    ∑ m ∈ range N, a m * max 0 (((m:ℝ) + 1) - c)
      = ∑ m ∈ range N, a m * (((m:ℝ) + 1) - c) + PsiW a c := by
  have hneg : ∑ m ∈ range N, a m * max 0 (c - ((m:ℝ) + 1)) = PsiW a c := by
    unfold PsiW
    rw [← Finset.sum_range_add_sum_Ico _ hN]
    have h2 : ∑ m ∈ Ico ⌊c⌋₊ N, a m * max 0 (c - ((m:ℝ) + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hm' : ⌊c⌋₊ ≤ m := (Finset.mem_Ico.mp hm).1
      have : c < (m:ℝ) + 1 := by
        have := Nat.lt_floor_add_one c
        have h3 : ((⌊c⌋₊:ℝ) + 1) ≤ (m:ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm'
        linarith
      rw [max_eq_left (by linarith), mul_zero]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m < ⌊c⌋₊ := Finset.mem_range.mp hm
    have : (m:ℝ) + 1 ≤ c := by
      have h1 : ((m + 1 : ℕ):ℝ) ≤ c := by
        have := Nat.floor_le hc
        have h4 : ((m + 1 : ℕ):ℝ) ≤ (⌊c⌋₊:ℝ) := by exact_mod_cast hm'
        linarith
      push_cast at h1; exact h1
    rw [max_eq_right (by linarith)]
  rw [← hneg, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rcases le_total c ((m:ℝ) + 1) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- Q32b: weighted lattice reduction: y>0, 2y ≤ N ⇒
  y·Σ_{m<N} a m · v((m+1)/y) = 2Ψ_a(y/2) − 3Ψ_a(y) + Ψ_a(2y). (a m = log(m+1) gives the r_log sum.) -/
theorem lattice_weighted_finite (a : ℕ → ℝ) {y : ℝ} (hy : 0 < y) {N : ℕ} (hN : 2 * y ≤ N) :
    y * ∑ m ∈ range N, a m * vk (((m:ℝ) + 1) / y)
      = 2 * PsiW a (y / 2) - 3 * PsiW a y + PsiW a (2 * y) := by
  rw [Finset.mul_sum]
  have e : ∀ m ∈ range N, y * (a m * vk (((m:ℝ) + 1) / y))
      = 2 * (a m * max 0 (((m:ℝ) + 1) - y / 2)) - 3 * (a m * max 0 (((m:ℝ) + 1) - y))
        + a m * max 0 (((m:ℝ) + 1) - 2 * y) := by
    intro m _
    have := vk_ramp hy ((m:ℝ) + 1)
    linear_combination (a m) * this
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [ramp_sum_w a (by linarith : 0 ≤ y / 2) (floor_le_N (by linarith) (by linarith)),
    ramp_sum_w a hy.le (floor_le_N hy.le (by linarith)),
    ramp_sum_w a (by linarith : 0 ≤ 2 * y) (floor_le_N (by linarith) hN)]
  have hlin : 2 * ∑ m ∈ range N, a m * (((m:ℝ) + 1) - y / 2) - 3 * ∑ m ∈ range N, a m * (((m:ℝ) + 1) - y)
      + ∑ m ∈ range N, a m * (((m:ℝ) + 1) - 2 * y) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro m _; ring
  linear_combination hlin

end Q32b



section Q32c
open Filter Topology Stirling

lemma log_stirling_telescope {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Real.log (stirlingSeq n) - Real.log (stirlingSeq (n + k)) ≤ 1 / (12 * (n:ℝ)) - 1 / (12 * ((n:ℝ) + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := log_stirlingSeq_sdiff_le (n + k)
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    have e : 1 / (12 * ((n + k : ℕ):ℝ) * (((n + k : ℕ):ℝ) + 1))
        = 1 / (12 * ((n:ℝ) + k)) - 1 / (12 * ((n:ℝ) + ((k + 1 : ℕ):ℝ))) := by
      push_cast; field_simp; ring
    rw [e] at h
    have : n + (k + 1) = n + k + 1 := by ring
    rw [this]
    push_cast at h ⊢
    linarith

/-- Robbins upper bound: log(stirlingSeq n) ≤ log √π + 1/(12n), n ≥ 1 -/
lemma log_stirlingSeq_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (n:ℝ)) := by
  have hlim : Tendsto (fun k : ℕ => Real.log (stirlingSeq n) - Real.log (stirlingSeq (n + k))) atTop
      (𝓝 (Real.log (stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Tendsto (fun k : ℕ => stirlingSeq (n + k)) atTop (𝓝 (Real.sqrt Real.pi)) :=
      tendsto_stirlingSeq_sqrt_pi.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
        (fun b => ⟨b, by omega⟩))
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    exact tendsto_const_nhds.sub (h1.log hpi)
  have hb : ∀ k : ℕ, Real.log (stirlingSeq n) - Real.log (stirlingSeq (n + k)) ≤ 1 / (12 * (n:ℝ)) := by
    intro k
    have := log_stirling_telescope hn k
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ 1 / (12 * ((n:ℝ) + k)) := by positivity
    linarith
  have := le_of_tendsto' hlim hb
  linarith

/-- Q32c: two-sided explicit Stirling, n ≥ 1:
  0 ≤ log n! − (n log n − n + (log n)/2 + log(2π)/2) ≤ 1/(12n). -/
theorem stirling_two_sided {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2 ≤ Real.log (n.factorial) ∧
    Real.log (n.factorial) ≤ (n:ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2 + 1 / (12 * (n:ℝ)) := by
  refine ⟨le_log_factorial_stirling (by omega), ?_⟩
  have hf := log_stirlingSeq_formula n
  have hu := log_stirlingSeq_le hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have e1 : Real.log (2 * (n:ℝ)) = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hn0.ne'
  have e2 : Real.log ((n:ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have e3 : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le]
  have e4 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := Real.log_mul (by norm_num) Real.pi_pos.ne'
  rw [e1, e2] at hf
  rw [e3] at hu
  rw [e4]
  nlinarith [hf, hu]

end Q32c

#print axioms stirling_two_sided
