import Mathlib

namespace Q36c
open Filter Topology Set

/-- B3(x)/6 and B2(x)/2 as polynomials. -/
noncomputable def Q3 (x : ℝ) : ℝ := (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x) / 6
noncomputable def Q2 (x : ℝ) : ℝ := (x ^ 2 - x) / 2 + 1 / 12
/-- periodic Bernoulli functions P3, P2 -/
noncomputable def P3 (t : ℝ) : ℝ := Q3 (Int.fract t)
noncomputable def P2 (t : ℝ) : ℝ := Q2 (Int.fract t)

theorem Q3_hasDerivAt (x : ℝ) : HasDerivAt Q3 (Q2 x) x := by
  unfold Q3 Q2
  have h := ((((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (3/2))).add
    ((hasDerivAt_id x).const_mul (1/2))).div_const 6)
  convert h using 1
  · funext y; simp
  · simp; ring

theorem P2_abs_le (t : ℝ) : |P2 t| ≤ 1 / 12 := by
  unfold P2 Q2
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  rw [abs_le]; constructor <;> nlinarith

theorem P3_abs_le (t : ℝ) : |P3 t| ≤ 241 / 30000 := by
  unfold P3 Q3
  set x := Int.fract t
  have h0 : 0 ≤ x := Int.fract_nonneg t
  have h1 : x < 1 := Int.fract_lt_one t
  rw [abs_le]; constructor
  · nlinarith [sq_nonneg (x - 7887/10000), mul_nonneg h0 (sq_nonneg (x - 7887/10000)),
      mul_nonneg (sub_nonneg.2 h1.le) (sq_nonneg (x - 7887/10000))]
  · nlinarith [sq_nonneg (x - 2113/10000), mul_nonneg h0 (sq_nonneg (x - 2113/10000)),
      mul_nonneg (sub_nonneg.2 h1.le) (sq_nonneg (x - 2113/10000))]

/-- on (m, m+1], P3 s = Q3 (s - m) and P2 s = Q2 (s - m) (endpoint: Q(0) = Q(1)). -/
theorem fract_Ioc {m : ℤ} {s : ℝ} (h1 : (m:ℝ) < s) (h2 : s ≤ m + 1) :
    P3 s = Q3 (s - m) ∧ P2 s = Q2 (s - m) := by
  rcases h2.lt_or_eq with h | h
  · have : Int.fract s = s - m := by
      rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, m, by ring⟩
    unfold P3 P2; rw [this]; exact ⟨rfl, rfl⟩
  · have : Int.fract s = 0 := by
      rw [Int.fract_eq_iff]; exact ⟨le_refl _, by norm_num, m + 1, by rw [h]; push_cast; ring⟩
    unfold P3 P2 Q3 Q2; rw [this, h]; constructor <;> ring

theorem fract_Ico {m : ℤ} {s : ℝ} (h1 : (m:ℝ) ≤ s) (h2 : s < m + 1) :
    P3 s = Q3 (s - m) ∧ P2 s = Q2 (s - m) := by
  have : Int.fract s = s - m := by
    rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, m, by ring⟩
  unfold P3 P2; rw [this]; exact ⟨rfl, rfl⟩

/-- Q36c-1: P3 is differentiable everywhere with derivative P2 (incl. at integers). -/
theorem P3_hasDerivAt (t : ℝ) : HasDerivAt P3 (P2 t) t := by
  set k : ℤ := ⌊t⌋
  set k' : ℤ := ⌈t⌉ - 1
  have hk1 : (k:ℝ) ≤ t := Int.floor_le t
  have hk2 : t < k + 1 := Int.lt_floor_add_one t
  have hk'1 : (k':ℝ) < t := by
    have := Int.ceil_lt_add_one t; simp only [k', Int.cast_sub, Int.cast_one]; linarith
  have hk'2 : t ≤ (k':ℝ) + 1 := by
    have := Int.le_ceil t; simp only [k', Int.cast_sub, Int.cast_one]; linarith
  -- right
  have hR : HasDerivWithinAt P3 (P2 t) (Ici t) t := by
    have h := ((Q3_hasDerivAt (t - k)).comp t ((hasDerivAt_id t).sub_const (k:ℝ))).hasDerivWithinAt (s := Ici t)
    have e2 : P2 t = Q2 (t - k) := (fract_Ico hk1 hk2).2
    rw [e2]
    refine HasDerivWithinAt.congr_of_eventuallyEq (by simpa using h) ?_ (fract_Ico hk1 hk2).1
    filter_upwards [Ico_mem_nhdsGE hk2] with s hs
    exact (fract_Ico (le_trans hk1 hs.1) hs.2).1
  have hL : HasDerivWithinAt P3 (P2 t) (Iic t) t := by
    have h := ((Q3_hasDerivAt (t - k')).comp t ((hasDerivAt_id t).sub_const (k':ℝ))).hasDerivWithinAt (s := Iic t)
    have e2 : P2 t = Q2 (t - k') := (fract_Ioc hk'1 hk'2).2
    rw [e2]
    refine HasDerivWithinAt.congr_of_eventuallyEq (by simpa using h) ?_ (fract_Ioc hk'1 hk'2).1
    filter_upwards [Ioc_mem_nhdsLE hk'1] with s hs
    exact (fract_Ioc hs.1 (le_trans hs.2 hk'2)).1
  have := hL.union hR
  rw [Iic_union_Ici] at this
  exact this.hasDerivAt univ_mem

end Q36c

namespace Q36c
open Filter Topology Set MeasureTheory

theorem Q2_cont : Continuous Q2 := by unfold Q2; fun_prop
theorem Q3_cont : Continuous Q3 := by unfold Q3; fun_prop

theorem P2_cont : Continuous P2 := by
  have h := ContinuousOn.comp_fract (s := fun x : ℝ => x) (f := fun (_ : ℝ) (y : ℝ) => Q2 y)
    ((Q2_cont.comp continuous_snd).continuousOn) continuous_id (by intro _; unfold Q2; norm_num)
  exact h

theorem P3_cont : Continuous P3 := by
  have h := ContinuousOn.comp_fract (s := fun x : ℝ => x) (f := fun (_ : ℝ) (y : ℝ) => Q3 y)
    ((Q3_cont.comp continuous_snd).continuousOn) continuous_id (by intro _; unfold Q3; norm_num)
  exact h

/-- Q36c-2: for 0 < a ≤ b, |∫_a^b P2(t)/t dt| ≤ 2·(241/30000)/a. -/
theorem integral_P2_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, P2 t / t| ≤ 2 * (241 / 30000) / a := by
  set M : ℝ := 241 / 30000
  have hpos : ∀ x ∈ uIcc a b, 0 < x := by
    intro x hx; rw [uIcc_of_le hab] at hx; linarith [hx.1]
  have hsub : uIcc a b ⊆ {x : ℝ | x ≠ 0} := fun x hx => (hpos x hx).ne'
  -- FTC for F = P3/t
  have hF : ∀ x ∈ uIcc a b, HasDerivAt (fun t => P3 t / t) (P2 x / x - P3 x / x ^ 2) x := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have := (P3_hasDerivAt x).div (hasDerivAt_id' x) hx0
    convert this using 1
    field_simp
    try ring
  have cont1 : ContinuousOn (fun t => P2 t / t) (uIcc a b) :=
    P2_cont.continuousOn.div continuousOn_id (fun x hx => (hpos x hx).ne')
  have cont2 : ContinuousOn (fun t => P3 t / t ^ 2) (uIcc a b) :=
    P3_cont.continuousOn.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have i1 := cont1.intervalIntegrable (μ := volume)
  have i2 := cont2.intervalIntegrable (μ := volume)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2] at hftc
  -- ∫ M/t² = M(1/a − 1/b)
  have hG : ∀ x ∈ uIcc a b, HasDerivAt (fun t => -M / t) (M / x ^ 2) x := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have := (hasDerivAt_id x).inv hx0
    have := this.const_mul (-M)
    convert this using 1
    · funext t; simp [div_eq_mul_inv]
    · try simp
      field_simp
      try ring
  have cont3 : ContinuousOn (fun t => M / t ^ 2) (uIcc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have i3 := cont3.intervalIntegrable (μ := volume)
  have hM := intervalIntegral.integral_eq_sub_of_hasDerivAt hG i3
  have up : ∫ t in a..b, P3 t / t ^ 2 ≤ ∫ t in a..b, M / t ^ 2 := by
    apply intervalIntegral.integral_mono_on hab i2 i3
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_le.1 (P3_abs_le x)).2
  have lo : -(∫ t in a..b, M / t ^ 2) ≤ ∫ t in a..b, P3 t / t ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hab i3.neg i2
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    show -(M / x ^ 2) ≤ P3 x / x ^ 2
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_le.1 (P3_abs_le x)).1
  have hb0 : 0 < b := by linarith
  have e3a := abs_le.1 (P3_abs_le a)
  have e3b := abs_le.1 (P3_abs_le b)
  have qa : |P3 a / a| ≤ M / a := by
    rw [abs_div, abs_of_pos ha]; exact div_le_div_of_nonneg_right (P3_abs_le a) ha.le
  have qb : |P3 b / b| ≤ M / b := by
    rw [abs_div, abs_of_pos hb0]; exact div_le_div_of_nonneg_right (P3_abs_le b) hb0.le
  have hMv : (-M / b) - (-M / a) = M / a - M / b := by ring
  rw [hMv] at hM
  have hMb : 0 ≤ M / b := by positivity
  have h2 : 2 * M / a = M / a + M / a := by ring
  rw [h2, abs_le]
  have qa' := abs_le.1 qa
  have qb' := abs_le.1 qb
  constructor <;> linarith

end Q36c

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms Q36c.Q3_hasDerivAt
#print axioms Q36c.P2_abs_le
#print axioms Q36c.P3_abs_le
#print axioms Q36c.fract_Ioc
#print axioms Q36c.fract_Ico
#print axioms Q36c.P3_hasDerivAt
#print axioms Q36c.Q2_cont
#print axioms Q36c.Q3_cont
#print axioms Q36c.P2_cont
#print axioms Q36c.P3_cont
#print axioms Q36c.integral_P2_div_le
