import Mathlib
/-! Q88: step (c) of lem:KL — c = −½ − (i/2) cot πθ, and telescoping for monotone sequences. -/

open Finset

/-- (e(θ) − 1)·(−½ − (i/2)·cot πθ) = 1, with t = πθ, sin t ≠ 0 (so c = (e(θ)−1)⁻¹ = −½ − (i/2)cot πθ) -/
theorem KL_c_cot_gen (c s k : ℂ) (hk : k*s = c) (hcs : c^2 + s^2 = 1) :
    ((2*c^2 - 1) + (2*s*c) * Complex.I - 1) * (-(1/2) - Complex.I/2 * k) = 1 := by
  linear_combination (-s*c*k)*Complex.I_sq + (c + Complex.I*s)*hk - Complex.I*k*hcs

theorem KL_c_cot (t : ℝ) (hs : Real.sin t ≠ 0) :
    (((Real.cos (2*t) : ℝ) : ℂ) + ((Real.sin (2*t) : ℝ) : ℂ) * Complex.I - 1)
      * (-(1/2) - Complex.I/2 * ((Real.cos t / Real.sin t : ℝ) : ℂ)) = 1 := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  push_cast
  have hs' : Complex.sin (t:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hs
  apply KL_c_cot_gen
  · exact div_mul_cancel₀ _ hs'
  · have := Real.cos_sq_add_sin_sq t
    exact_mod_cast this

/-- difference of two c's: |c₁ − c₂| = ½|k₁ − k₂| for c_j = −½ − (i/2)k_j, k_j real -/
theorem KL_c_diff (k1 k2 : ℝ) :
    ‖(-(1/2) - Complex.I/2 * (k1:ℂ)) - (-(1/2) - Complex.I/2 * (k2:ℂ))‖ = (1/2)*|k1 - k2| := by
  have : (-(1/2) - Complex.I/2 * (k1:ℂ)) - (-(1/2) - Complex.I/2 * (k2:ℂ))
      = (-(Complex.I)/2) * ((k1 - k2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp [norm_neg]

/-- telescoping: for a monotone real sequence (either direction), Σ_{n<N} |a(n+1) − a n| = |a N − a 0| -/
theorem tele_monotone (a : ℕ → ℝ) (N : ℕ) (h : Monotone a ∨ Antitone a) :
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

#print axioms KL_c_cot
#print axioms KL_c_diff
#print axioms tele_monotone
