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

#print axioms Hfun_iteratedDeriv_eq_Hext
#print axioms Hfun_alpha_cauchy
