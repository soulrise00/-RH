import Mathlib
/-! Q90b: trigonometric combination of lem:KL.
 For α, β ∈ [πλ, π − πλ]:  1/(2 sin α) + 1/(2 sin β) + ½|cot α − cot β| ≤ cot(πλ/2)  (cot written as cos/sin;
 cot(πλ/2) written as tan(π/2 − πλ/2)). No monotonicity of cot is needed: split on the sign of cot α − cot β. -/

open Real

lemma tan_mono_aux {x y : ℝ} (hx : -(π/2) < x) (hy : y < π/2) (hxy : x ≤ y) : tan x ≤ tan y :=
  Real.strictMonoOn_tan.monotoneOn ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy

lemma half_tan (b : ℝ) (hs : sin b ≠ 0) : (1 - cos b) / sin b = tan (b/2) := by
  have hb : b = 2*(b/2) := by ring
  have hc : cos (b/2) ≠ 0 := by
    intro h; apply hs; rw [hb, sin_two_mul, h]; ring
  have hs2 : sin (b/2) ≠ 0 := by
    intro h; apply hs; rw [hb, sin_two_mul, h]; ring
  rw [hb, cos_two_mul, sin_two_mul, tan_eq_sin_div_cos, ← hb]
  field_simp
  nlinarith [sin_sq_add_cos_sq (b/2)]

lemma half_cot (a : ℝ) (hs : sin a ≠ 0) : (1 + cos a) / sin a = tan (π/2 - a/2) := by
  have ha : a = 2*(a/2) := by ring
  have hc : cos (a/2) ≠ 0 := by
    intro h; apply hs; rw [ha, sin_two_mul, h]; ring
  have hs2 : sin (a/2) ≠ 0 := by
    intro h; apply hs; rw [ha, sin_two_mul, h]; ring
  rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, ha, cos_two_mul, sin_two_mul, ← ha]
  field_simp
  ring

theorem KL_trig (l a b : ℝ) (hl : 0 < l)
    (ha : π*l ≤ a) (ha' : a ≤ π - π*l) (hb : π*l ≤ b) (hb' : b ≤ π - π*l) :
    1/(2*sin a) + 1/(2*sin b) + (1/2)*|cos a / sin a - cos b / sin b| ≤ tan (π/2 - π*l/2) := by
  have hpi := Real.pi_pos
  have hpl : 0 < π*l := mul_pos hpi hl
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have T : tan (π/2 - π*l/2) = tan (π/2 - π*l/2) := rfl
  have ca : tan (π/2 - a/2) ≤ tan (π/2 - π*l/2) := tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have cb : tan (π/2 - b/2) ≤ tan (π/2 - π*l/2) := tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have ta : tan (a/2) ≤ tan (π/2 - π*l/2) := tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have tb : tan (b/2) ≤ tan (π/2 - π*l/2) := tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have e1 := half_cot a hsa.ne'
  have e2 := half_tan b hsb.ne'
  have e3 := half_tan a hsa.ne'
  have e4 := half_cot b hsb.ne'
  rcases le_total 0 (cos a / sin a - cos b / sin b) with h | h
  · rw [abs_of_nonneg h]
    have : 1/(2*sin a) + 1/(2*sin b) + (1/2)*(cos a / sin a - cos b / sin b)
        = (1/2)*((1 + cos a)/sin a + (1 - cos b)/sin b) := by field_simp; ring
    rw [this, e1, e2]; linarith
  · rw [abs_of_nonpos h]
    have : 1/(2*sin a) + 1/(2*sin b) + (1/2)*(-(cos a / sin a - cos b / sin b))
        = (1/2)*((1 - cos a)/sin a + (1 + cos b)/sin b) := by field_simp; ring
    rw [this, e3, e4]; linarith

#print axioms KL_trig
