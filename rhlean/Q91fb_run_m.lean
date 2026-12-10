import Mathlib
/-! Q91f-b: on an interval avoiding all δ-neighbourhoods of integers, a continuous G stays in one [m+δ, m+1−δ]. -/

theorem run_single_m (G : ℝ → ℝ) (x y δ : ℝ) (hxy : x ≤ y) (hδ : 0 < δ)
    (hc : ContinuousOn G (Set.Icc x y))
    (hav : ∀ t ∈ Set.Icc x y, ∀ k : ℤ, δ ≤ |G t - k|) :
    ∃ m : ℤ, ∀ t ∈ Set.Icc x y, (m:ℝ) + δ ≤ G t ∧ G t ≤ m + 1 - δ := by
  set m := ⌊G x⌋ with hm
  have hx : x ∈ Set.Icc x y := ⟨le_refl x, hxy⟩
  have hlow : ∀ t ∈ Set.Icc x y, (m:ℝ) < G t := by
    intro t ht
    by_contra hcon; push_neg at hcon
    have hsub : Set.Icc x t ⊆ Set.Icc x y := Set.Icc_subset_Icc (le_refl x) ht.2
    have hmem : (m:ℝ) ∈ Set.Icc (G t) (G x) := ⟨hcon, Int.floor_le _⟩
    obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc' ht.1 (hc.mono hsub) hmem
    have := hav s (hsub hs) m
    rw [hGs, sub_self, abs_zero] at this; linarith
  have hup : ∀ t ∈ Set.Icc x y, G t < (m:ℝ) + 1 := by
    intro t ht
    by_contra hcon; push_neg at hcon
    have hsub : Set.Icc x t ⊆ Set.Icc x y := Set.Icc_subset_Icc (le_refl x) ht.2
    have hmem : ((m+1 : ℤ):ℝ) ∈ Set.Icc (G x) (G t) := by
      push_cast; exact ⟨(Int.lt_floor_add_one _).le, hcon⟩
    obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc ht.1 (hc.mono hsub) hmem
    have := hav s (hsub hs) (m+1)
    rw [hGs, sub_self, abs_zero] at this; linarith
  refine ⟨m, fun t ht => ?_⟩
  have h1 := hav t ht m
  have h2 := hav t ht (m+1)
  have l := hlow t ht; have u := hup t ht
  rw [abs_of_pos (by linarith)] at h1
  push_cast at h2
  rw [abs_of_neg (by linarith)] at h2
  constructor <;> linarith

#print axioms run_single_m
