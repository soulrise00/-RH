import Mathlib
/-! Q90a: abstract assembly of lem:KL — (b) + (c) + triangle inequality.
 |S| ≤ |c_0| + |1 + c_M| + ½ |k_M − k_0| when c_n = −½ − (i/2) k_n, k monotone, |x_n| = 1. -/

open Finset

theorem KL_parts' (x c : ℕ → ℂ) : ∀ M : ℕ, (∀ n ≤ M, x n = (x (n+1) - x n) * c n) →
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

theorem tele_monotone' (a : ℕ → ℝ) (N : ℕ) (h : Monotone a ∨ Antitone a) :
    ∑ n ∈ range N, |a (n+1) - a n| = |a N - a 0| := by
  rcases h with h | h
  · have : ∀ n, |a (n+1) - a n| = a (n+1) - a n := fun n =>
      abs_of_nonneg (by linarith [h (Nat.le_succ n)])
    simp_rw [this]
    rw [Finset.sum_range_sub a N, abs_of_nonneg (by linarith [h (Nat.zero_le N)])]
  · have : ∀ n, |a (n+1) - a n| = a n - a (n+1) := fun n => by
      rw [abs_of_nonpos (by linarith [h (Nat.le_succ n)])]; ring
    simp_rw [this]
    rw [Finset.sum_range_sub' a N, abs_of_nonpos (by linarith [h (Nat.zero_le N)])]
    ring

theorem KL_assembly (x c : ℕ → ℂ) (k : ℕ → ℝ) (M : ℕ)
    (hx : ∀ n, ‖x n‖ = 1)
    (hrec : ∀ n ≤ M, x n = (x (n+1) - x n) * c n)
    (hc : ∀ n, c n = -(1/2) - Complex.I/2 * (k n : ℂ))
    (hk : Monotone k ∨ Antitone k) :
    ‖∑ n ∈ range (M+2), x n‖ ≤ ‖c 0‖ + ‖1 + c M‖ + (1/2) * |k M - k 0| := by
  rw [KL_parts' x c M hrec]
  have hd : ∀ n, ‖c n - c (n+1)‖ = (1/2) * |k (n+1) - k n| := by
    intro n
    rw [hc n, hc (n+1)]
    have : (-(1/2) - Complex.I/2 * (k n : ℂ)) - (-(1/2) - Complex.I/2 * (k (n+1) : ℂ))
        = (Complex.I/2) * ((k (n+1) - k n : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hsum : ‖∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖ ≤ (1/2) * |k M - k 0| := by
    calc ‖∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖
        ≤ ∑ n ∈ range M, ‖x (n+1) * (c n - c (n+1))‖ := norm_sum_le _ _
      _ = ∑ n ∈ range M, (1/2) * |k (n+1) - k n| := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, hx, one_mul, hd]
      _ = (1/2) * |k M - k 0| := by rw [← Finset.mul_sum, tele_monotone' k M hk]
  have h1 : ‖x (M+1) * (1 + c M)‖ = ‖1 + c M‖ := by rw [norm_mul, hx, one_mul]
  have h2 : ‖x 0 * c 0‖ = ‖c 0‖ := by rw [norm_mul, hx, one_mul]
  calc ‖x (M+1) * (1 + c M) - x 0 * c 0 + ∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖
      ≤ ‖x (M+1) * (1 + c M) - x 0 * c 0‖ + ‖∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖ := norm_add_le _ _
    _ ≤ ‖x (M+1) * (1 + c M)‖ + ‖x 0 * c 0‖ + ‖∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖c 0‖ + ‖1 + c M‖ + (1/2) * |k M - k 0| := by rw [h1, h2]; linarith

#print axioms KL_assembly
