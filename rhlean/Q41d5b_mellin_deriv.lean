import Mathlib
open Real Set Filter Asymptotics Topology MeasureTheory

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

#print axioms mellin_iteratedDeriv
