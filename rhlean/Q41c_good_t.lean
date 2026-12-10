import Mathlib
open Complex Set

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

#print axioms exists_good_t

