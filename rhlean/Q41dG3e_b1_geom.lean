import Mathlib
open Complex Set Metric Filter Topology

lemma Z1_ne_zero_of_one_le_re' {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · intro h
    apply riemannZeta_ne_zero_of_one_le_re hs
    rw [riemannZeta_eq_inv_sub_mul h1, h, mul_zero]

/-- G3e(b)-1: the α-disc of thm:Gint step (2): for α>1 there is r4>0 with
closedBall(α,r4) ⊆ {Re s>0, ζ₁(s)≠0}. -/
theorem exists_r4 (α : ℝ) (hα : 1 < α) :
    ∃ r4 : ℝ, 0 < r4 ∧ closedBall (α:ℂ) r4 ⊆ {s : ℂ | 0 < s.re ∧ riemannZeta₁ s ≠ 0} := by
  have hO : IsOpen {s : ℂ | riemannZeta₁ s ≠ 0} :=
    isOpen_compl_singleton.preimage differentiable_riemannZeta₁.continuous
  have hαO : (α:ℂ) ∈ {s : ℂ | riemannZeta₁ s ≠ 0} :=
    Z1_ne_zero_of_one_le_re' (by simp; linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO _ hαO
  refine ⟨min (ε/2) (1/2), by positivity, ?_⟩
  intro z hz
  rw [mem_closedBall] at hz
  have hz1 : dist z α ≤ 1/2 := le_trans hz (min_le_right _ _)
  have hz2 : dist z α < ε := lt_of_le_of_lt (le_trans hz (min_le_left _ _)) (by linarith)
  refine ⟨?_, hball (mem_ball.mpr hz2)⟩
  have hre : |z.re - α| ≤ dist z α := by
    rw [Complex.dist_eq]
    have := Complex.abs_re_le_norm (z - (α:ℂ))
    simpa using this
  have := (abs_le.mp (le_trans hre hz1)).1
  linarith

/-- G3e(b)-2: a function continuous on a sphere is bounded there (M1, M2 of step (2)). -/
theorem exists_sphere_bound (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (hf : ContinuousOn f (sphere c r)) :
    ∃ M : ℝ, ∀ z ∈ sphere c r, ‖f z‖ ≤ M :=
  (isCompact_sphere c r).exists_bound_of_continuousOn hf

/-- G3e(b)-3: choice of r3 strictly between r and r', with closedBall(s,r3) ⊆ ball(s,r'). -/
theorem exists_r3 (s : ℂ) (r r' : ℝ) (h0 : 0 ≤ r) (h : r < r') :
    ∃ r3 : ℝ, 0 < r3 ∧ r < r3 ∧ closedBall s r3 ⊆ ball s r' := by
  refine ⟨(r + r')/2, by linarith, by linarith, ?_⟩
  exact closedBall_subset_ball (by linarith)

/-- G3e(b)-4: on ball(s_t, r') with r' the gap to the second-nearest zero, ρ is the only zero. -/
theorem only_zero_in_ball (s ρ : ℂ) (r' : ℝ)
    (hgap : ∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist s ρ') :
    ∀ z ∈ ball s r', z ≠ ρ → riemannZeta₁ z ≠ 0 := by
  intro z hz hne h0
  have := hgap z h0 hne
  rw [mem_ball, dist_comm] at hz
  linarith

#print axioms exists_r4
#print axioms exists_sphere_bound
#print axioms exists_r3
#print axioms only_zero_in_ball
