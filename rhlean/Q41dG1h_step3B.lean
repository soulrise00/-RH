import Mathlib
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

#print axioms weight_gamma
#print axioms step3_B
