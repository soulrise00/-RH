import Mathlib

open Real

/-- Chernoff base: for 0 < a, a ≠ 1, a * e^{1-a} < 1. -/
theorem chernoff_base_lt_one {a : ℝ} (_ha : 0 < a) (ha1 : a ≠ 1) : a * Real.exp (1 - a) < 1 := by
  have h1 : (a - 1) + 1 < Real.exp (a - 1) := Real.add_one_lt_exp (sub_ne_zero.mpr ha1)
  have h2 : a < Real.exp (a - 1) := by linarith
  have h3 : Real.exp (a - 1) * Real.exp (1 - a) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (1 - a) := Real.exp_pos _
  nlinarith

/-- Parameters of step (1): kappa = (1+λ)/2, a = 1/kappa < 1, b = λ/kappa > 1, b* = (1+b)/2 > 1,
q = max (a e^{1-a}) (b* e^{1-b*}) < 1. -/
theorem gint_q_lt_one {lam : ℝ} (hlam : 1 < lam) :
    max ((1 / ((1 + lam) / 2)) * Real.exp (1 - 1 / ((1 + lam) / 2)))
        (((1 + lam / ((1 + lam) / 2)) / 2) * Real.exp (1 - (1 + lam / ((1 + lam) / 2)) / 2)) < 1 := by
  have hk : 1 < (1 + lam) / 2 := by linarith
  have hkp : 0 < (1 + lam) / 2 := by linarith
  have ha : 0 < 1 / ((1 + lam) / 2) := by positivity
  have ha1 : 1 / ((1 + lam) / 2) < 1 := by rw [div_lt_one hkp]; exact hk
  have hb : 1 < lam / ((1 + lam) / 2) := by rw [lt_div_iff₀ hkp]; linarith
  apply max_lt
  · exact chernoff_base_lt_one ha (ne_of_lt ha1)
  · apply chernoff_base_lt_one <;> [linarith; (intro h; linarith)]

/-- Choice of alpha: for 0 ≤ q < 1 and any θ there is α > 1 with q(α-θ) ≤ α-1. -/
theorem exists_alpha {q θ : ℝ} (_hq0 : 0 ≤ q) (hq : q < 1) : ∃ α : ℝ, 1 < α ∧ q * (α - θ) ≤ α - 1 := by
  refine ⟨max 2 ((1 - q * θ) / (1 - q)), by
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  have h1q : 0 < 1 - q := by linarith
  have hge : (1 - q * θ) / (1 - q) ≤ max 2 ((1 - q * θ) / (1 - q)) := le_max_right _ _
  have : 1 - q * θ ≤ max 2 ((1 - q * θ) / (1 - q)) * (1 - q) := by
    rw [div_le_iff₀ h1q] at hge; exact hge
  nlinarith

/-- Step (3) sign trick: B ≤ c with 0 ≤ c implies |B| ≤ 2c - B. -/
theorem abs_le_two_sub {B c : ℝ} (hc : 0 ≤ c) (hB : B ≤ c) : |B| ≤ 2 * c - B := by
  rcases le_total 0 B with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

#print axioms gint_q_lt_one
#print axioms exists_alpha
#print axioms abs_le_two_sub

