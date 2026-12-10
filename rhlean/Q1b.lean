import Mathlib
open Complex intervalIntegral

noncomputable def Vc (s : ℂ) : ℂ := ((2:ℂ) ^ (s + 1) - 3 + (2:ℂ) ^ (-s)) / (s * (s + 1))

lemma pow_int (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) (r : ℂ) (hr : 0 < r.re) :
    ∫ u in a..b, (u:ℂ) ^ (r - 1) = ((b:ℂ) ^ r - (a:ℂ) ^ r) / r := by
  have h := integral_cpow (a := a) (b := b) (r := r - 1) (Or.inl (by simp; linarith))
  simpa using h

lemma mul_cpow_sub_one (u : ℝ) (hu : 0 < u) (s : ℂ) : (u:ℂ) * (u:ℂ) ^ (s - 1) = (u:ℂ) ^ (s + 1 - 1) := by
  have hu0 : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [show s + 1 - 1 = (s - 1) + 1 by ring, Complex.cpow_add _ _ hu0, Complex.cpow_one]; ring

lemma piece1 (s : ℂ) (hs : 0 < s.re) :
    ∫ u in (1/2:ℝ)..1, (2 * (u:ℂ) - 1) * (u:ℂ) ^ (s - 1)
      = 2 * ((1 - ((1/2:ℝ):ℂ) ^ (s + 1)) / (s + 1)) - (1 - ((1/2:ℝ):ℂ) ^ s) / s := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have e : ∀ u ∈ Set.uIcc (1/2:ℝ) 1, (2 * (u:ℂ) - 1) * (u:ℂ) ^ (s - 1)
      = 2 * (u:ℂ) ^ (s + 1 - 1) - (u:ℂ) ^ (s - 1) := by
    intro u hu
    have hu' : 0 < u := by
      rcases Set.mem_uIcc.mp hu with h | h <;> linarith [h.1, h.2]
    rw [← mul_cpow_sub_one u hu' s]; ring
  rw [integral_congr e, integral_sub, integral_const_mul,
    pow_int _ _ (by norm_num) (by norm_num) _ hs1, pow_int _ _ (by norm_num) (by norm_num) _ hs]
  · simp
  · apply IntervalIntegrable.const_mul
    exact (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
  · exact (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))

lemma piece2 (s : ℂ) (hs : 0 < s.re) :
    ∫ u in (1:ℝ)..2, (2 - (u:ℂ)) * (u:ℂ) ^ (s - 1)
      = 2 * (((2:ℝ):ℂ) ^ s - 1) / s - (((2:ℝ):ℂ) ^ (s + 1) - 1) / (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have e : ∀ u ∈ Set.uIcc (1:ℝ) 2, (2 - (u:ℂ)) * (u:ℂ) ^ (s - 1)
      = 2 * (u:ℂ) ^ (s - 1) - (u:ℂ) ^ (s + 1 - 1) := by
    intro u hu
    have hu' : 0 < u := by
      rcases Set.mem_uIcc.mp hu with h | h <;> linarith [h.1, h.2]
    rw [← mul_cpow_sub_one u hu' s]; ring
  rw [integral_congr e, integral_sub, integral_const_mul,
    pow_int _ _ (by norm_num) (by norm_num) _ hs, pow_int _ _ (by norm_num) (by norm_num) _ hs1]
  · simp; ring
  · apply IntervalIntegrable.const_mul
    exact (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
  · exact (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))

lemma half_cpow (s : ℂ) : ((1/2:ℝ):ℂ) ^ s = ((2:ℂ) ^ s)⁻¹ := by
  rw [show ((1/2:ℝ):ℂ) = (2:ℂ)⁻¹ by push_cast; ring]
  rw [Complex.inv_cpow]
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
  exact Real.pi_pos.ne

/-- Mellin transform of the triangle kernel, split at u = 1, equals the closed form (Re s > 0). -/
theorem mellin_v_closed (s : ℂ) (hs : 0 < s.re) :
    (∫ u in (1/2:ℝ)..1, (2 * (u:ℂ) - 1) * (u:ℂ) ^ (s - 1))
      + (∫ u in (1:ℝ)..2, (2 - (u:ℂ)) * (u:ℂ) ^ (s - 1)) = Vc s := by
  rw [piece1 s hs, piece2 s hs, half_cpow, half_cpow]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have h2 : (2:ℂ) ≠ 0 := by norm_num
  have hw : (2:ℂ) ^ s ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; norm_num
  have e1 : (2:ℂ) ^ (s + 1) = 2 * (2:ℂ) ^ s := by
    rw [Complex.cpow_add _ _ h2, Complex.cpow_one]; ring
  have e2 : (2:ℂ) ^ (-s) = ((2:ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have c2 : ((2:ℝ):ℂ) = (2:ℂ) := by norm_num
  unfold Vc
  rw [c2, e1, e2]
  field_simp
  ring

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms pow_int
#print axioms mul_cpow_sub_one
#print axioms piece1
#print axioms piece2
#print axioms half_cpow
#print axioms mellin_v_closed
