import Mathlib
open Complex Filter Topology

noncomputable section
noncomputable def Vc (s : ℂ) : ℂ := ((2:ℂ) ^ (s + 1) - 3 + (2:ℂ) ^ (-s)) / (s * (s + 1))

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



/-- the meromorphic right side of Q3's mellin_B. -/
def Hfun (s : ℂ) : ℂ := -(deriv riemannZeta s / riemannZeta s) * Vc s - (3/4) / (s - 1)

/-- its continuation across s = 1: the pole of -Vζ'/ζ at 1 cancels against -(3/4)/(s-1). -/
def Hext (s : ℂ) : ℂ := -(Vc s * (deriv riemannZeta₁ s / riemannZeta₁ s)) + dslope Vc 1 s

/-- Q41d-G2b (i): Hfun = Hext wherever s ≠ 1 and ζ₁(s) ≠ 0. -/
theorem Hfun_eq_Hext {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta₁ s ≠ 0) : Hfun s = Hext s := by
  have h := logderiv_split hs1 hz
  unfold Hfun Hext
  linear_combination -h

lemma Z1_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · intro h
    apply riemannZeta_ne_zero_of_one_le_re hs
    rw [riemannZeta_eq_inv_sub_mul h1, h, mul_zero]

/-- Q41d-G2b (ii): Hext is holomorphic on U = {Re s > 0, ζ₁(s) ≠ 0} (in particular at s = 1). -/
theorem Hext_differentiableOn :
    DifferentiableOn ℂ Hext {s : ℂ | 0 < s.re ∧ riemannZeta₁ s ≠ 0} := by
  intro s hs
  have hs0 : 0 < s.re := hs.1
  have hU : {z : ℂ | 0 < z.re} ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0
  have hVd : DifferentiableAt ℂ Vc s := (Vc_differentiableOn s hs0).differentiableAt hU
  have hZa : AnalyticAt ℂ riemannZeta₁ s := differentiable_riemannZeta₁.analyticAt s
  have hZ' : DifferentiableAt ℂ (deriv riemannZeta₁) s := hZa.deriv.differentiableAt
  have hds : DifferentiableAt ℂ (dslope Vc 1) s := by
    have h1 : {z : ℂ | 0 < z.re} ∈ 𝓝 (1:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    have := (Complex.differentiableOn_dslope h1).mpr Vc_differentiableOn
    exact (this s hs0).differentiableAt hU
  apply DifferentiableAt.differentiableWithinAt
  unfold Hext
  exact ((hVd.mul (hZ'.div (differentiable_riemannZeta₁ s) hs.2)).neg).add hds

/-- Q41d-G2b (iii): on Re s > 1 all derivatives of Hfun are those of Hext. -/
theorem Hfun_iteratedDeriv_eq_Hext (ν : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv ν Hfun s = iteratedDeriv ν Hext s := by
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have h : Hfun =ᶠ[𝓝 s] Hext := Filter.mem_of_superset hU (fun z (hz : 1 < z.re) => by
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    exact Hfun_eq_Hext hz1 (Z1_ne_zero_of_one_le_re hz.le))
  exact h.iteratedDeriv_eq ν

/-- Q41d-G2b (iv): Cauchy bound at the real point α for any radius r3 such that the closed
  disc lies in {Re > 0, ζ₁ ≠ 0} (no restriction r3 < α - 1: the pole at 1 is removable). -/
theorem Hfun_alpha_cauchy (ν : ℕ) (α r3 M : ℝ) (hα : 1 < α) (hr3 : 0 < r3)
    (hdisc : Metric.closedBall (α:ℂ) r3 ⊆ {s : ℂ | 0 < s.re ∧ riemannZeta₁ s ≠ 0})
    (hM : ∀ z ∈ Metric.sphere (α:ℂ) r3, ‖Hext z‖ ≤ M) :
    ‖iteratedDeriv ν Hfun (α:ℂ)‖ / (ν.factorial : ℝ) ≤ M / r3 ^ ν := by
  rw [Hfun_iteratedDeriv_eq_Hext ν (by simpa using hα)]
  have hF : DiffContOnCl ℂ Hext (Metric.ball (α:ℂ) r3) :=
    (Hext_differentiableOn.mono hdisc).diffContOnCl_ball le_rfl
  have hf : (0:ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  rw [div_le_iff₀ hf]
  calc _ ≤ ν.factorial * M / r3 ^ ν := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le ν hr3 hF hM
    _ = M / r3 ^ ν * ν.factorial := by ring

end


section Q1part
open Complex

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


end Q1part

section Q41bpart
open Complex Metric Nat

/-- Q41b (i): iterated derivative of the simple-pole part. -/
theorem pole_iteratedDeriv (n : ℕ) (c ρ s : ℂ) :
    iteratedDeriv n (fun z => c * (z - ρ)⁻¹) s
      = c * ((-1) ^ n * (n ! : ℂ) * (s - ρ) ^ (-1 - n : ℤ)) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv_linear_sub n (1:ℂ) ρ
  simp only [one_mul, one_pow, mul_one] at h
  rw [h]

theorem pole_iteratedDeriv_norm (n : ℕ) (c ρ s : ℂ) :
    ‖iteratedDeriv n (fun z => c * (z - ρ)⁻¹) s‖ / (n ! : ℝ)
      = ‖c‖ / ‖s - ρ‖ ^ (n + 1) := by
  rw [pole_iteratedDeriv]
  have hf : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have he : (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [he, zpow_neg, zpow_natCast]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, Complex.norm_natCast]
  field_simp

/-- Q41b (ii): Cauchy lower bound at a point whose nearest singularity is an isolated simple pole.
If F = c/(z-ρ) + g with g holomorphic on the open disc of radius r3 about s, continuous on its
closure, |g| ≤ M on the circle, and ρ ≠ s, then ‖F^{(n)}(s)‖/n! ≥ ‖c‖ r^{-n-1} - M r3^{-n}, r=|s-ρ|. -/
theorem pole_cauchy_lower (n : ℕ) (c ρ s : ℂ) (g : ℂ → ℂ) (r3 M : ℝ) (hr3 : 0 < r3)
    (hs : s ≠ ρ) (hg : DiffContOnCl ℂ g (ball s r3)) (hM : ∀ z ∈ sphere s r3, ‖g z‖ ≤ M) :
    ‖c‖ / ‖s - ρ‖ ^ (n + 1) - M / r3 ^ n
      ≤ ‖iteratedDeriv n (fun z => c * (z - ρ)⁻¹ + g z) s‖ / (n ! : ℝ) := by
  have hf : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hgc : ContDiffAt ℂ n g s := by
    have h1 : ContDiffOn ℂ n g (ball s r3) :=
      (hg.differentiableOn.contDiffOn isOpen_ball).of_le le_top
    exact h1.contDiffAt (ball_mem_nhds s hr3)
  have hpc : ContDiffAt ℂ n (fun z => c * (z - ρ)⁻¹) s := by
    apply contDiffAt_const.mul
    exact (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hs)
  have hadd : iteratedDeriv n (fun z => c * (z - ρ)⁻¹ + g z) s
      = iteratedDeriv n (fun z => c * (z - ρ)⁻¹) s + iteratedDeriv n g s :=
    iteratedDeriv_add hpc hgc
  have hgb : ‖iteratedDeriv n g s‖ ≤ n ! * M / r3 ^ n :=
    norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr3 hg hM
  have hp := pole_iteratedDeriv_norm n c ρ s
  rw [hadd, ← hp]
  have tri : ∀ A B : ℂ, ‖A‖ - ‖B‖ ≤ ‖A + B‖ := by
    intro A B
    have h := norm_sub_le (A + B) B
    simp only [add_sub_cancel_right] at h
    linarith
  have tri := tri (iteratedDeriv n (fun z => c * (z - ρ)⁻¹) s) (iteratedDeriv n g s)
  have hgb' : ‖iteratedDeriv n g s‖ / (n ! : ℝ) ≤ M / r3 ^ n := by
    rw [div_le_iff₀ hf]; calc _ ≤ n ! * M / r3 ^ n := hgb
      _ = M / r3 ^ n * n ! := by ring
  have := div_le_div_of_nonneg_right tri hf.le
  rw [sub_div] at this
  linarith

/-- Q41b (iii): Cauchy upper bound at the real point α (F holomorphic on the disc). -/
theorem cauchy_upper (n : ℕ) (F : ℂ → ℂ) (a : ℂ) (r3 M : ℝ) (hr3 : 0 < r3)
    (hF : DiffContOnCl ℂ F (ball a r3)) (hM : ∀ z ∈ sphere a r3, ‖F z‖ ≤ M) :
    ‖iteratedDeriv n F a‖ / (n ! : ℝ) ≤ M / r3 ^ n := by
  have hf : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf]
  calc _ ≤ n ! * M / r3 ^ n := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr3 hF hM
    _ = M / r3 ^ n * n ! := by ring



end Q41bpart

section Q41d2part
open Complex Filter Topology

/-- Q41d-2 (i): near an isolated zero of finite order m, h'/h = m/(z-ρ) + G with G analytic at ρ. -/
theorem logderiv_principal_part (h : ℂ → ℂ) (ρ : ℂ) (hh : AnalyticAt ℂ h ρ)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, h z = 0) :
    ∃ m : ℕ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧
      ∀ᶠ z in 𝓝[≠] ρ, deriv h z / h z = (m:ℂ) / (z - ρ) + G z := by
  obtain ⟨n, g, hg, hg0, heq⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  refine ⟨n, fun z => deriv g z / g z, hg.deriv.div hg hg0, ?_⟩
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hga : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ g z := hg.eventually_analyticAt
  have heq2 : ∀ᶠ z in 𝓝 ρ, h =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := by
    filter_upwards [heq.eventually_nhds] with y hy
    exact hy.mono fun x hx => by simpa [smul_eq_mul] using hx
  have hall := (hgne.and (hga.and heq2))
  filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with z ⟨hgz, hgaz, hez⟩ hzρ
  have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hd : deriv h z = (n:ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    rw [hez.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - ρ) ^ n) ((n:ℂ) * (z - ρ) ^ (n - 1)) z := by
      have := (hasDerivAt_pow n (z - ρ)).comp z ((hasDerivAt_id z).sub_const ρ)
      simpa [Function.comp_def] using this
    exact (h1.mul hgaz.differentiableAt.hasDerivAt).deriv
  have hv : h z = (z - ρ) ^ n * g z := by simpa using hez.eq_of_nhds
  rw [hd, hv]
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp



/-- Q41d-2 (ii): the zero is genuine (m ≥ 1) when h ρ = 0. -/
theorem order_pos_of_zero (h : ℂ → ℂ) (ρ : ℂ) (hh : AnalyticAt ℂ h ρ) (h0 : h ρ = 0)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, h z = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧
      ∀ᶠ z in 𝓝[≠] ρ, deriv h z / h z = (m:ℂ) / (z - ρ) + G z := by
  obtain ⟨n, g, hg, hg0, heq⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  obtain ⟨m, G, hG, hev⟩ := logderiv_principal_part h ρ hh hnz
  -- re-derive with the same n: easier to show n ≥ 1 and reuse the construction
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h' | h'
    · subst h'
      have := heq.self_of_nhds
      simp [h0] at this
      exact absurd this.symm hg0
    · exact h'
  refine ⟨n, hn, fun z => deriv g z / g z, hg.deriv.div hg hg0, ?_⟩
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hga : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ g z := hg.eventually_analyticAt
  have heq2 : ∀ᶠ z in 𝓝 ρ, h =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := by
    filter_upwards [heq.eventually_nhds] with y hy
    exact hy.mono fun x hx => by simpa [smul_eq_mul] using hx
  have hall := (hgne.and (hga.and heq2))
  filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with z ⟨hgz, hgaz, hez⟩ hzρ
  have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hd : deriv h z = (n:ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    rw [hez.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - ρ) ^ n) ((n:ℂ) * (z - ρ) ^ (n - 1)) z := by
      have := (hasDerivAt_pow n (z - ρ)).comp z ((hasDerivAt_id z).sub_const ρ)
      simpa [Function.comp_def] using this
    exact (h1.mul hgaz.differentiableAt.hasDerivAt).deriv
  have hv : h z = (z - ρ) ^ n * g z := by simpa using hez.eq_of_nhds
  rw [hd, hv]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp

/-- Q41d-2 (iii): multiplying by V analytic at ρ: V·m/(z−ρ) = mV(ρ)/(z−ρ) + m·dslope V ρ z. -/
theorem mul_principal_part (V : ℂ → ℂ) (ρ z : ℂ) (m : ℂ) (hz : z ≠ ρ) :
    V z * (m / (z - ρ)) = m * V ρ / (z - ρ) + m * dslope V ρ z := by
  rw [dslope_of_ne V hz, slope_def_field]
  have : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  field_simp
  ring



end Q41d2part

section Q41d3part
open Complex Filter Topology Set

/-- Q41d-3 (i): removing a simple pole. If f is holomorphic on U∖{ρ} (U open, ρ ∈ U) and
f = c/(z−ρ) + G on a punctured neighbourhood of ρ with G analytic at ρ, then
g := (z ↦ if z = ρ then G ρ else f z − c/(z−ρ)) is holomorphic on U. -/
theorem remove_simple_pole (f G : ℂ → ℂ) (c ρ : ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f (U \ {ρ})) (hG : AnalyticAt ℂ G ρ)
    (hev : ∀ᶠ z in 𝓝[≠] ρ, f z = c / (z - ρ) + G z) :
    DifferentiableOn ℂ (fun z => if z = ρ then G ρ else f z - c / (z - ρ)) U := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases hzρ : z = ρ
  · subst hzρ
    have heq : (fun w => if w = z then G z else f w - c / (w - z)) =ᶠ[𝓝 z] G := by
      have h1 : ∀ᶠ w in 𝓝[≠] z, (if w = z then G z else f w - c / (w - z)) = G w := by
        filter_upwards [hev, self_mem_nhdsWithin] with w hw hwz
        rw [if_neg (show w ≠ z from hwz), hw]; ring
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with w hw
      by_cases hwz : w = z
      · subst hwz; simp
      · exact hw hwz
    exact (hG.differentiableAt).congr_of_eventuallyEq heq
  · have hopen : IsOpen (U \ {ρ}) := hU.sdiff isClosed_singleton
    have hmem : U \ {ρ} ∈ 𝓝 z := hopen.mem_nhds ⟨hz, hzρ⟩
    have hfd : DifferentiableAt ℂ f z := hf.differentiableAt hmem
    have h2 : DifferentiableAt ℂ (fun w : ℂ => c / (w - ρ)) z :=
      by
        have hne : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
        fun_prop (disch := exact hne)
    have hpd : DifferentiableAt ℂ (fun w => f w - c / (w - ρ)) z := hfd.sub h2
    apply hpd.congr_of_eventuallyEq
    filter_upwards [hmem] with w hw
    rw [if_neg (show w ≠ ρ from hw.2)]

/-- Q41d-3 (ii): dslope of a function holomorphic on an open set U ∋ ρ is holomorphic on U. -/
theorem dslope_differentiableOn (V : ℂ → ℂ) (ρ : ℂ) (U : Set ℂ) (hU : IsOpen U) (hρ : ρ ∈ U)
    (hV : DifferentiableOn ℂ V U) : DifferentiableOn ℂ (dslope V ρ) U :=
  (Complex.differentiableOn_dslope (hU.mem_nhds hρ)).mpr hV



end Q41d3part

section G2c
open Complex Filter Topology Metric

lemma Vc_analyticAt {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Vc z :=
  Vc_differentiableOn.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

lemma dslope_Vc_analyticAt (a : ℂ) (ha : 0 < a.re) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (dslope Vc a) z := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((Complex.differentiableOn_dslope (hU.mem_nhds ha)).mpr Vc_differentiableOn).analyticAt
    (hU.mem_nhds hz)

/-- Q41d-G2c (i): Laurent split of Hext at a zero ρ of ζ₁ (Re ρ > 0) of order m ≥ 1:
  Hext = c_ρ/(z-ρ) + G near ρ, c_ρ = -m·V(ρ) ≠ 0, G analytic at ρ. -/
theorem Hext_principal_part {ρ : ℂ} (hρ : 0 < ρ.re) (h0 : riemannZeta₁ ρ = 0)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, riemannZeta₁ z = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ (-(m:ℂ) * Vc ρ ≠ 0) ∧ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧
      ∀ᶠ z in 𝓝[≠] ρ, Hext z = (-(m:ℂ) * Vc ρ) / (z - ρ) + G z := by
  obtain ⟨m, hm, G0, hG0, hev⟩ :=
    order_pos_of_zero riemannZeta₁ ρ (differentiable_riemannZeta₁.analyticAt ρ) h0 hnz
  have hc : -(m:ℂ) * Vc ρ ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_) (Vc_ne_zero hρ)
    exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨m, hm, hc, fun z => -((m:ℂ) * dslope Vc ρ z) - Vc z * G0 z + dslope Vc 1 z, ?_, ?_⟩
  · exact (((analyticAt_const.mul (dslope_Vc_analyticAt ρ hρ hρ)).neg).sub
      ((Vc_analyticAt hρ).mul hG0)).add (dslope_Vc_analyticAt 1 (by simp) hρ)
  · filter_upwards [hev, self_mem_nhdsWithin] with z hz hzρ
    have hzρ' : z ≠ ρ := Set.mem_compl_singleton_iff.mp hzρ
    unfold Hext
    rw [hz, mul_add, mul_principal_part Vc ρ z (m:ℂ) hzρ']
    ring

/-- Q41d-G2c (ii): Cauchy lower bound at s ≠ ρ for Hext with a removable remainder. -/
theorem Hext_lower (n : ℕ) {ρ s c : ℂ} (G : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHU : DifferentiableOn ℂ Hext (U \ {ρ})) (hG : AnalyticAt ℂ G ρ)
    (hev : ∀ᶠ z in 𝓝[≠] ρ, Hext z = c / (z - ρ) + G z) (r3 M : ℝ) (hr3 : 0 < r3)
    (hs : s ≠ ρ) (hball : closedBall s r3 ⊆ U)
    (hM : ∀ z ∈ sphere s r3, ‖(if z = ρ then G ρ else Hext z - c / (z - ρ))‖ ≤ M) :
    ‖c‖ / ‖s - ρ‖ ^ (n + 1) - M / r3 ^ n ≤ ‖iteratedDeriv n Hext s‖ / (n.factorial : ℝ) := by
  set g : ℂ → ℂ := fun z => if z = ρ then G ρ else Hext z - c / (z - ρ) with hgdef
  have hgd : DifferentiableOn ℂ g U := remove_simple_pole Hext G c ρ U hU hHU hG hev
  have hgc : DiffContOnCl ℂ g (ball s r3) := (hgd.mono hball).diffContOnCl_ball le_rfl
  have h := pole_cauchy_lower n c ρ s g r3 M hr3 hs hgc hM
  have heq : (fun z => c * (z - ρ)⁻¹ + g z) =ᶠ[𝓝 s] Hext := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    have hz' : z ≠ ρ := hz
    simp only [hgdef, if_neg hz']
    ring
  rwa [heq.iteratedDeriv_eq n] at h

/-- Q41d-G2c (iii): the same lower bound for Hfun at a point with Re s > 1. -/
theorem Hfun_lower (n : ℕ) {ρ s c : ℂ} (hs1 : 1 < s.re) (G : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHU : DifferentiableOn ℂ Hext (U \ {ρ})) (hG : AnalyticAt ℂ G ρ)
    (hev : ∀ᶠ z in 𝓝[≠] ρ, Hext z = c / (z - ρ) + G z) (r3 M : ℝ) (hr3 : 0 < r3)
    (hs : s ≠ ρ) (hball : closedBall s r3 ⊆ U)
    (hM : ∀ z ∈ sphere s r3, ‖(if z = ρ then G ρ else Hext z - c / (z - ρ))‖ ≤ M) :
    ‖c‖ / ‖s - ρ‖ ^ (n + 1) - M / r3 ^ n ≤ ‖iteratedDeriv n Hfun s‖ / (n.factorial : ℝ) := by
  rw [Hfun_iteratedDeriv_eq_Hext n hs1]
  exact Hext_lower n G U hU hHU hG hev r3 M hr3 hs hball hM

end G2c

#print axioms Hext_principal_part
#print axioms Hfun_lower
