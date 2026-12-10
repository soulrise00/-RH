import Mathlib

namespace Q36

/-- φ(n,f) = ∫_0^f (s-1/2)/(n+s) ds in closed form. -/
noncomputable def phi (n f : ℝ) : ℝ := f - (n + 1/2) * Real.log (1 + f / n)

theorem phi_le_zero {n f : ℝ} (hn : 0 < n) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : phi n f ≤ 0 := by
  unfold phi
  rcases hf0.eq_or_lt with h | h
  · subst h; simp
  have ha : 0 < n / f := div_pos hn h
  have hs := Real.hasSum_log_one_add_inv ha
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have hinv : (n / f)⁻¹ = f / n := inv_div n f
  rw [hinv] at h0
  have e : (2:ℝ) * (1 / (2 * ((0:ℕ):ℝ) + 1)) * (1 / (2 * (n / f) + 1)) ^ (2 * 0 + 1) = 2 * f / (2 * n + f) := by
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_one, div_one, mul_one]
    field_simp
  rw [e] at h0
  have key : f ≤ (n + 1/2) * (2 * f / (2 * n + f)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have := mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ n + 1/2)
  linarith

theorem phi_ge {n f : ℝ} (hn : 0 < n) (hf0 : 0 ≤ f) : -(1 / (8 * n)) ≤ phi n f := by
  unfold phi
  set u : ℝ := (f + 1 / (8 * n)) / (n + 1/2) with hu
  have hu0 : 0 ≤ u := by positivity
  have hpoly : 1 + f / n ≤ 1 + u + u ^ 2 / 2 := by
    have iden : (1 + u + u ^ 2 / 2) - (1 + f / n) = (4 * n * (2 * f - 1) - 1) ^ 2 / (32 * n ^ 2 * (2 * n + 1) ^ 2) := by
      rw [hu]; field_simp; ring
    have : 0 ≤ (4 * n * (2 * f - 1) - 1) ^ 2 / (32 * n ^ 2 * (2 * n + 1) ^ 2) := by positivity
    linarith
  have hexp := Real.quadratic_le_exp_of_nonneg hu0
  have hlog : Real.log (1 + f / n) ≤ u := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith
  have := mul_le_mul_of_nonneg_left hlog (by linarith : (0:ℝ) ≤ n + 1/2)
  have hu' : (n + 1/2) * u = f + 1 / (8 * n) := by
    rw [hu]; field_simp
  linarith

/-- Two-sided bound used in lem:lattice part 2: -1/(8n) ≤ ∫_0^f (s-1/2)/(n+s) ds ≤ 0. -/
theorem phi_bounds {n f : ℝ} (hn : 0 < n) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    -(1 / (8 * n)) ≤ phi n f ∧ phi n f ≤ 0 := ⟨phi_ge hn hf0, phi_le_zero hn hf0 hf1⟩

end Q36

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms Q36.phi_le_zero
#print axioms Q36.phi_ge
#print axioms Q36.phi_bounds
