import Mathlib
open Real MeasureTheory Set


/-- Q41d-4e(i): I-part.  For n>0, c>0, 0≤A:
  ∫_{(A,B]} e^{-cu} u^{n-1} du ≤ c^{-n} Γ(n). -/
theorem inner_part_bound (n c A B : ℝ) (hn : 0 < n) (hc : 0 < c) (hA : 0 ≤ A) :
    ∫ u in Ioc A B, exp (-(c*u)) * u^(n-1) ≤ c^(-n) * Gamma n := by
  have hI : IntegrableOn (fun u : ℝ => exp (-(c*u)) * u^(n-1)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n-1) (b := c)
      (by linarith) (by norm_num) hc
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have hsub : Ioc A B ⊆ Ioi 0 := fun u hu => lt_of_le_of_lt hA hu.1
  have hmono : ∫ u in Ioc A B, exp (-(c*u)) * u^(n-1) ≤ ∫ u in Ioi 0, exp (-(c*u)) * u^(n-1) :=
    setIntegral_mono_set hI
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun u (hu : (0:ℝ) < u) => by
        have := hu.le; positivity)))
      (Filter.Eventually.of_forall hsub)
  have heq : ∫ u in Ioi 0, exp (-(c*u)) * u^(n-1) = c^(-n) * Gamma n := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi hn hc
    rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le] at this
    rw [← this]; congr 1; ext u; ring
  linarith

#print axioms inner_part_bound

