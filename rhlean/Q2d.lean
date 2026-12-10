import Mathlib
open MeasureTheory Set Filter Topology
open scoped Nat ENNReal

lemma exp_tsum (y : ℝ) : Real.exp y = ∑' n : ℕ, y ^ n / n ! := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Q2 step (c): Tonelli/exponential-series step of Landau's lemma. -/
theorem integrable_shift_of_summable {f : ℝ → ℝ} (hf : ∀ x, 1 < x → 0 ≤ f x) (hfm : Measurable f)
    {c t : ℝ} (ht : 0 ≤ t)
    (hint : ∀ n : ℕ, IntegrableOn (fun x : ℝ => f x * Real.log x ^ n * x ^ (-c - 1)) (Ioi 1))
    (hsum : Summable (fun n : ℕ => t ^ n / n ! * ∫ x in Ioi (1:ℝ), f x * Real.log x ^ n * x ^ (-c - 1))) :
    IntegrableOn (fun x : ℝ => f x * x ^ (-(c - t) - 1)) (Ioi 1) := by
  set h : ℕ → ℝ → ℝ := fun n x => t ^ n / n ! * (f x * Real.log x ^ n * x ^ (-c - 1)) with hh
  have hnn : ∀ n, ∀ x, 1 < x → 0 ≤ h n x := fun n x hx => by
    simp only [hh]
    have := hf x hx; have := Real.log_nonneg hx.le
    positivity
  have hpt : ∀ x, 1 < x → f x * x ^ (-(c - t) - 1) = ∑' n, h n x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have e1 : x ^ (-(c - t) - 1) = Real.exp (t * Real.log x) * x ^ (-c - 1) := by
      rw [show -(c - t) - 1 = t + (-c - 1) by ring, Real.rpow_add hx0, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
    rw [e1, exp_tsum]
    simp only [hh]
    rw [← tsum_mul_right, ← tsum_mul_left]
    congr 1; funext n; rw [mul_pow]; ring
  have hmeas : Measurable (fun x : ℝ => f x * x ^ (-(c - t) - 1)) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun x : ℝ => f x * x ^ (-(c - t) - 1)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have := hf x hx; have : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    positivity
  rw [hasFiniteIntegral_iff_ofReal hae]
  have hsumx : ∀ x, 1 < x → Summable (fun n => h n x) := by
    intro x hx
    simp only [hh]
    have := (Real.summable_pow_div_factorial (t * Real.log x)).mul_right (f x * x ^ (-c - 1))
    convert this using 1; funext n; rw [mul_pow]; ring
  have step1 : ∫⁻ x in Ioi (1:ℝ), ENNReal.ofReal (f x * x ^ (-(c - t) - 1))
      = ∫⁻ x in Ioi (1:ℝ), ∑' n, ENNReal.ofReal (h n x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx1 : (1:ℝ) < x := hx
    rw [hpt x hx1, ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n x hx1) (hsumx x hx1)]
  have hint' : ∀ n, IntegrableOn (h n) (Ioi 1) := fun n => (hint n).const_mul _
  have step2 : ∀ n, ∫⁻ x in Ioi (1:ℝ), ENNReal.ofReal (h n x)
      = ENNReal.ofReal (t ^ n / n ! * ∫ x in Ioi (1:ℝ), f x * Real.log x ^ n * x ^ (-c - 1)) := by
    intro n
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint' n)]
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => hnn n x hx)
  rw [step1, lintegral_tsum (fun n => (by fun_prop : Measurable fun x => ENNReal.ofReal (h n x)).aemeasurable)]
  simp_rw [step2]
  have hnn2 : ∀ n, 0 ≤ t ^ n / n ! * ∫ x in Ioi (1:ℝ), f x * Real.log x ^ n * x ^ (-c - 1) := by
    intro n
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx1 : (1:ℝ) < x := hx
    have := hf x hx1; have := Real.log_nonneg hx1.le; have : (0:ℝ) < x := by linarith
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn2 hsum]
  exact ENNReal.ofReal_lt_top

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms exp_tsum
#print axioms integrable_shift_of_summable
