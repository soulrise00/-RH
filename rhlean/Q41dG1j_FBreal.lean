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


#print axioms FB_deriv_norm_le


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

#print axioms FB_deriv_real
