import Mathlib
open Complex MeasureTheory Set

/-- Q3c: ∫_1^∞ (3/4) X^{-s} dX = (3/4)/(s-1) for Re s > 1. -/
theorem mellin_main_term (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Ioi (1:ℝ), (3/4 : ℂ) * (x:ℂ) ^ (-s) = (3/4) / (s - 1) := by
  rw [integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) (by norm_num)]
  have h1 : s - 1 ≠ 0 := by
    intro h; have : (s - 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have h2 : -s + 1 ≠ 0 := by intro h; apply h1; linear_combination -h
  simp
  field_simp
  ring

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms mellin_main_term
