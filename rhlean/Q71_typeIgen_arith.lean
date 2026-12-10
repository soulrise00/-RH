import Mathlib
/-! Q71: Lean certificate for the arithmetic of lem:typeIgen (paper v1.60).
(1) exponents: s ≤ 5/6 and λ ≥ max(1-s,(2s-1)/3) give 3s-2 ≤ 1/2 and s - 3λ/2 ≤ 1/2;
(2) constants: if z ≤ 1209/1000 (z = ζ(3), hand bound 1+1/8+1/27+1/64+1/32 < 1.209), then 1280 z/π³ ≤ 50;
    and (5/π²)(384+480) ≤ 440. -/

theorem typeIgen_exponents (s l : ℝ) (hs : s ≤ 5/6) (hl1 : 1 - s ≤ l) (hl2 : (2*s-1)/3 ≤ l) :
    3*s - 2 ≤ 1/2 ∧ s - 3/2*l ≤ 1/2 := by
  constructor <;> linarith

theorem typeIgen_const1 (z : ℝ) (hz : z ≤ 1209/1000) : 1280 * z / Real.pi^3 ≤ 50 := by
  have hp : (3.1415:ℝ) < Real.pi := Real.pi_gt_d4
  have hp3 : (3.1415:ℝ)^3 < Real.pi^3 := by
    have : (0:ℝ) ≤ 3.1415 := by norm_num
    exact pow_lt_pow_left₀ hp this (by norm_num)
  have hpos : 0 < Real.pi^3 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith

theorem typeIgen_const2 : 5 / Real.pi^2 * (384 + 480) ≤ 440 := by
  have hp : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have hp2 : (3.14:ℝ)^2 < Real.pi^2 := by
    exact pow_lt_pow_left₀ hp (by norm_num) (by norm_num)
  have hpos : 0 < Real.pi^2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

theorem zeta3_partial_bound : (1:ℝ) + 1/8 + 1/27 + 1/64 + 1/32 < 1209/1000 := by norm_num

#print axioms typeIgen_exponents
#print axioms typeIgen_const1
#print axioms typeIgen_const2
