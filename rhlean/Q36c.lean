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

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms Q36c.Q3_hasDerivAt
#print axioms Q36c.P2_abs_le
#print axioms Q36c.P3_abs_le
#print axioms Q36c.fract_Ioc
#print axioms Q36c.fract_Ico
#print axioms Q36c.P3_hasDerivAt
