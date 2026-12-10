import Mathlib
/-! Q89: step (b) of lem:KL — summation by parts.
 If x_n = (x_{n+1} − x_n) c_n for n ≤ M, then (with N = M+1)
 Σ_{n=0}^{N} x_n = x_N (1 + c_{N−1}) − x_0 c_0 + Σ_{0<n<N} x_n (c_{n−1} − c_n). -/

open Finset

theorem KL_parts (x c : ℕ → ℂ) : ∀ M : ℕ, (∀ n ≤ M, x n = (x (n+1) - x n) * c n) →
    ∑ n ∈ range (M+2), x n
      = x (M+1) * (1 + c M) - x 0 * c 0 + ∑ n ∈ range M, x (n+1) * (c n - c (n+1)) := by
  intro M
  induction M with
  | zero =>
    intro h
    have h0 := h 0 le_rfl
    simp [Finset.sum_range_succ]
    linear_combination h0
  | succ M ih =>
    intro h
    have hM := ih (fun n hn => h n (by omega))
    have h1 := h (M+1) le_rfl
    rw [Finset.sum_range_succ, hM, Finset.sum_range_succ (fun n => x (n+1) * (c n - c (n+1)))]
    linear_combination h1

#print axioms KL_parts
