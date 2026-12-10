import Mathlib
/-! Q86: trigonometric endgame of lem:KL (Kusmin–Landau). -/

open Real

lemma tan_mono_aux {x y : ℝ} (hx : -(π/2) < x) (hy : y < π/2) (hxy : x ≤ y) : tan x ≤ tan y :=
  Real.strictMonoOn_tan.monotoneOn ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy

/-- each half-angle term is at most cot(πλ/2) = tan(π/2 − πλ/2) -/
theorem KL_endgame (l a b : ℝ) (hl : 0 < l) (hl2 : l ≤ 1/2)
    (ha : π*l ≤ a) (ha' : a ≤ π - π*l) (hb : π*l ≤ b) (hb' : b ≤ π - π*l) :
    (1/2) * (tan (π/2 - a/2) + tan (b/2)) ≤ tan (π/2 - π*l/2) := by
  have hpi := Real.pi_pos
  have hpl : 0 < π*l := mul_pos hpi hl
  have h1 : tan (π/2 - a/2) ≤ tan (π/2 - π*l/2) :=
    tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have h2 : tan (b/2) ≤ tan (π/2 - π*l/2) :=
    tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  linarith

/-- half-angle identities used in the proof: (1+cos a)/sin a = cot(a/2), (1−cos b)/sin b = tan(b/2) -/
theorem half_angle_tan (b : ℝ) (hc : cos (b/2) ≠ 0) :
    (1 - cos b) / sin b = tan (b/2) := by
  have hb : b = 2*(b/2) := by ring
  rw [hb, cos_two_mul, sin_two_mul, tan_eq_sin_div_cos]
  rw [← hb]
  by_cases hs : sin (b/2) = 0
  · simp [hs]
  · field_simp
    nlinarith [sin_sq_add_cos_sq (b/2)]

theorem half_angle_cot (a : ℝ) (hs : sin (a/2) ≠ 0) (hc : cos (a/2) ≠ 0) :
    (1 + cos a) / sin a = tan (π/2 - a/2) := by
  rw [tan_pi_div_two_sub, tan_eq_sin_div_cos]
  have ha : a = 2*(a/2) := by ring
  rw [ha, cos_two_mul, sin_two_mul, ← ha]
  field_simp
  ring

#print axioms KL_endgame
#print axioms half_angle_tan
#print axioms half_angle_cot
