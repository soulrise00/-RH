import Mathlib
/-! Q84: k-assembly of lem:typeIgen (ii): with K0 = L/Y the two tail terms collapse to L^{-1/2}. -/

theorem typeIgen_ii_collapse (L Y : ℝ) (hL : 0 < L) (hY : 0 < Y) :
    (5/Real.pi^2) * (384 / (Real.sqrt Y * Real.sqrt (L/Y))
      + 480 * L / (Real.sqrt Y ^ 3 * Real.sqrt (L/Y) ^ 3))
      = (5*864/Real.pi^2) / Real.sqrt L := by
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hq : Real.sqrt (L/Y) = Real.sqrt L / Real.sqrt Y := Real.sqrt_div' L hY.le
  have hLL : L = Real.sqrt L ^ 2 := (Real.sq_sqrt hL.le).symm
  rw [hq]
  conv_lhs => rw [show (480:ℝ) * L = 480 * Real.sqrt L ^ 2 by rw [← hLL]]
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp
  ring

/-- with the numerical fact 5·864/π² ≤ 440 (Q71) the contribution of k > K0 is ≤ 440 L^{-1/2} -/
theorem typeIgen_ii_bound (L Y : ℝ) (hL : 0 < L) (hY : 0 < Y)
    (hc : 5*864/Real.pi^2 ≤ 440) :
    (5/Real.pi^2) * (384 / (Real.sqrt Y * Real.sqrt (L/Y))
      + 480 * L / (Real.sqrt Y ^ 3 * Real.sqrt (L/Y) ^ 3)) ≤ 440 / Real.sqrt L := by
  rw [typeIgen_ii_collapse L Y hL hY]
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  exact div_le_div_of_nonneg_right hc hsL.le

/-- (i): 8/Y · 32L/(π k Y) = 256 L/(π k Y²) and 5/π² · 256/π · ζ3 ≤ 50 when ζ3 < 1.209 -/
theorem typeIgen_i_const (L Y k : ℝ) (hY : 0 < Y) (hk : 0 < k) :
    (8/Y) * (32*L/(Real.pi*k*Y)) = 256*L/(Real.pi*k*Y^2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp; ring

#print axioms typeIgen_ii_bound
#print axioms typeIgen_i_const
