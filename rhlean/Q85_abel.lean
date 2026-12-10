import Mathlib
/-! Q85: Abel-summation step of lem:typeIgen. For nonincreasing weights w ≥ 0 and partial sums bounded by M,
  ‖Σ_{i<n} w_i z_i‖ ≤ w_0 · M. (Reversing the order turns the paper's increasing w and tail sums into this.) -/

open Finset

theorem abel_antitone (w : ℕ → ℝ) (z : ℕ → ℂ) (M : ℝ) (n : ℕ)
    (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hS : ∀ m ≤ n, ‖∑ j ∈ range m, z j‖ ≤ M) :
    ‖∑ i ∈ range n, w i • z i‖ ≤ w 0 * M := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hS 0 (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; exact mul_nonneg (hw0 0) hM
  rw [Finset.sum_range_by_parts]
  have h1 : ‖w (n-1) • ∑ j ∈ range n, z j‖ ≤ w (n-1) * M := by
    rw [norm_smul, Real.norm_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left (hS n le_rfl) (hw0 _)
  have h2 : ‖∑ i ∈ range (n-1), (w (i+1) - w i) • ∑ j ∈ range (i+1), z j‖
      ≤ ∑ i ∈ range (n-1), (w i - w (i+1)) * M := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi => ?_)
    have hi' : i + 1 ≤ n := by simp at hi; omega
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hw (Nat.le_succ i)])]
    have := hS (i+1) hi'
    have hd : 0 ≤ w i - w (i+1) := by linarith [hw (Nat.le_succ i)]
    nlinarith
  have h3 : ∑ i ∈ range (n-1), (w i - w (i+1)) * M = (w 0 - w (n-1)) * M := by
    rw [← Finset.sum_mul, Finset.sum_range_sub' w (n-1)]
  calc ‖w (n-1) • ∑ j ∈ range n, z j - ∑ i ∈ range (n-1), (w (i+1) - w i) • ∑ j ∈ range (i+1), z j‖
      ≤ ‖w (n-1) • ∑ j ∈ range n, z j‖ + ‖∑ i ∈ range (n-1), (w (i+1) - w i) • ∑ j ∈ range (i+1), z j‖ :=
        norm_sub_le _ _
    _ ≤ w (n-1) * M + (w 0 - w (n-1)) * M := by linarith
    _ = w 0 * M := by ring

#print axioms abel_antitone
