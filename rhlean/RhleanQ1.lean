import Mathlib

/-!
Q1 (part a): closed form numerator factorization and nonvanishing of
  V(s) = (2^{s+1} - 3 + 2^{-s}) / (s (s+1))   for Re s > 0.
(The Mellin-integral identity V(s) = ∫ v(u) u^{s-1} du is part b, not yet formalized.)
-/

open Complex

noncomputable def Vc (s : ℂ) : ℂ := ((2:ℂ) ^ (s + 1) - 3 + (2:ℂ) ^ (-s)) / (s * (s + 1))

lemma two_cpow_ne_zero (s : ℂ) : (2:ℂ) ^ s ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; norm_num

lemma numer_factor (s : ℂ) :
    (2:ℂ) ^ (s + 1) - 3 + (2:ℂ) ^ (-s)
      = (2 * (2:ℂ) ^ s - 1) * ((2:ℂ) ^ s - 1) / (2:ℂ) ^ s := by
  have h0 := two_cpow_ne_zero s
  rw [Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_one, Complex.cpow_neg]
  field_simp
  ring

lemma norm_two_cpow (s : ℂ) : ‖(2:ℂ) ^ s‖ = (2:ℝ) ^ s.re := by
  have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) s
  simpa using this

theorem Vc_ne_zero {s : ℂ} (hs : 0 < s.re) : Vc s ≠ 0 := by
  have hw : (1:ℝ) < ‖(2:ℂ) ^ s‖ := by
    rw [norm_two_cpow]; exact Real.one_lt_rpow (by norm_num) hs
  have h1 : (2:ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : (2:ℂ) ^ s = 1 := sub_eq_zero.mp h
    rw [this, norm_one] at hw; exact lt_irrefl _ hw
  have h2 : 2 * (2:ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : 2 * (2:ℂ) ^ s = 1 := sub_eq_zero.mp h
    have hn : ‖2 * (2:ℂ) ^ s‖ = 1 := by rw [this, norm_one]
    rw [norm_mul] at hn
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [this] at hn
    linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  unfold Vc
  rw [numer_factor]
  exact div_ne_zero (div_ne_zero (mul_ne_zero h2 h1) (two_cpow_ne_zero s)) (mul_ne_zero hs0 hs1)

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms two_cpow_ne_zero
#print axioms numer_factor
#print axioms norm_two_cpow
#print axioms Vc_ne_zero
