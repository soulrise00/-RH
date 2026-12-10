import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace Prime07

private theorem log_two_bounds :
    (69314 : ℝ) / 100000 ≤ Real.log 2 ∧ Real.log 2 ≤ 69316 / 100000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 : ℝ) / 2) (by rw [abs_of_nonneg (by norm_num)]; norm_num) 18
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ 103 / 231 by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ 793 / 1817 by norm_num)] at h
  constructor <;> linarith [h.1, h.2]

private theorem log_924_bounds :
    (681 : ℝ) / 100 ≤ Real.log 924 ∧ Real.log 924 ≤ 683 / 100 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (103 : ℝ) / 231) (by rw [abs_of_nonneg (by norm_num)]; norm_num) 18
  have he : (1 : ℝ) - 103 / 231 = 2^9 / 924 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ 103 / 231 by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ 793 / 1817 by norm_num)] at h
  constructor <;> linarith [h.1, h.2, log_two_bounds.1, log_two_bounds.2]

private theorem log_4096_bounds :
    (831 : ℝ) / 100 ≤ Real.log 4096 ∧ Real.log 4096 ≤ 832 / 100 := by
  have he : (4096 : ℝ) = 2^12 := by norm_num
  rw [he, Real.log_pow]
  norm_num
  constructor <;> linarith [log_two_bounds.1, log_two_bounds.2]

private theorem log_7268_bounds :
    (8889 : ℝ) / 1000 ≤ Real.log 7268 ∧ Real.log 7268 ≤ 8892 / 1000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (793 : ℝ) / 1817) (by rw [abs_of_nonneg (by norm_num)]; norm_num) 18
  have he : (1 : ℝ) - 793 / 1817 = 2^12 / 7268 := by norm_num
  rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ 103 / 231 by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ 793 / 1817 by norm_num)] at h
  constructor <;> linarith [h.1, h.2, log_two_bounds.1, log_two_bounds.2]

/-- Inclusive cutoff predicate in the published first-cell computation. -/
def CutoffAdmits (x d : ℕ) : Prop :=
  (d : ℝ)^14 * Real.log (2 * (x : ℝ))^2 ≤ (x : ℝ)^13

private theorem cutoff_from_bracket (x D : ℕ) (L H : ℝ)
    (hL : 0 ≤ L) (h₁ : L ≤ Real.log (2 * (x : ℝ)))
    (h₂ : Real.log (2 * (x : ℝ)) ≤ H)
    (ha : (D : ℝ)^14 * H^2 ≤ (x : ℝ)^13)
    (hb : (x : ℝ)^13 < (D + 1 : ℝ)^14 * L^2) (d : ℕ) :
    CutoffAdmits x d ↔ d ≤ D := by
  unfold CutoffAdmits
  have hlog : 0 ≤ Real.log (2 * (x : ℝ)) := hL.trans h₁
  constructor
  · intro hd
    by_contra hc
    have hnat : D + 1 ≤ d := by omega
    have hd' : (D : ℝ) + 1 ≤ d := by exact_mod_cast hnat
    have hm : (D + 1 : ℝ)^14 * L^2 ≤ (d : ℝ)^14 * Real.log (2 * (x : ℝ))^2 := by
      gcongr
    exact (not_lt_of_ge hd) (hb.trans_le hm)
  · intro hd
    have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
    calc
      (d : ℝ)^14 * Real.log (2 * (x : ℝ))^2 ≤ (D : ℝ)^14 * H^2 := by gcongr
      _ ≤ (x : ℝ)^13 := ha

theorem cutoff_462 (d : ℕ) : CutoffAdmits 462 d ↔ d ≤ 226 := by
  apply cutoff_from_bracket 462 226 (681/100) (683/100)
  · norm_num
  · convert log_924_bounds.1 using 2; norm_num
  · convert log_924_bounds.2 using 2; norm_num
  · norm_num
  · norm_num

theorem cutoff_2048 (d : ℕ) : CutoffAdmits 2048 d ↔ d ≤ 877 := by
  apply cutoff_from_bracket 2048 877 (831/100) (832/100)
  · norm_num
  · convert log_4096_bounds.1 using 2; norm_num
  · convert log_4096_bounds.2 using 2; norm_num
  · norm_num
  · norm_num

theorem cutoff_3634 (d : ℕ) : CutoffAdmits 3634 d ↔ d ≤ 1480 := by
  apply cutoff_from_bracket 3634 1480 (8889/1000) (8892/1000)
  · norm_num
  · convert log_7268_bounds.1 using 2; norm_num
  · convert log_7268_bounds.2 using 2; norm_num
  · norm_num
  · norm_num

#print axioms cutoff_462
#print axioms cutoff_2048
#print axioms cutoff_3634

end Prime07
