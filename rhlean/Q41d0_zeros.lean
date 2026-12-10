import Mathlib
open Complex Set Metric Filter Topology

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

#print axioms zeros_countable
#print axioms exists_nearest_zero
#print axioms infDist_vertical_lipschitz

