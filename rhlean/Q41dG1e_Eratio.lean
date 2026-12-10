import Mathlib
open Real

/-- Q41d-G1e: the E-part ratio of thm:Gint step (4) is < 1 under the NON-strict
  hypothesis c ≥ κ(1-θ):  0<r<α-θ, θ<1<α, κ>0, c ≥ κ(1-θ) ⇒ r·e^{-c/(κ(α-1))} < α-1. -/
theorem gint_E_ratio_lt {r α θ κ c : ℝ} (hr : 0 < r) (hrα : r < α - θ) (hθ : θ < 1)
    (hα : 1 < α) (hκ : 0 < κ) (hc : κ * (1 - θ) ≤ c) :
    r * exp (-(c / (κ * (α - 1)))) < α - 1 := by
  have ha : 0 < α - 1 := by linarith
  set x := (1 - θ) / (α - 1) with hx
  have hx0 : 0 < x := div_pos (by linarith) ha
  -- e^{-c/(κ(α-1))} ≤ e^{-x}
  have h1 : exp (-(c / (κ * (α - 1)))) ≤ exp (-x) := by
    apply exp_le_exp.mpr
    have : x ≤ c / (κ * (α - 1)) := by
      rw [hx, le_div_iff₀ (mul_pos hκ ha)]
      have : (1 - θ) / (α - 1) * (κ * (α - 1)) = κ * (1 - θ) := by field_simp
      linarith
    linarith
  -- (α-θ) e^{-x} ≤ α-1  ⇔  1+x ≤ e^x
  have h2 : (α - θ) * exp (-x) ≤ α - 1 := by
    have hαθ : α - θ = (α - 1) * (1 + x) := by rw [hx]; field_simp; ring
    rw [hαθ, mul_assoc]
    have : (1 + x) * exp (-x) ≤ 1 := by
      have he := add_one_le_exp x
      have hp : 0 < exp (-x) := exp_pos _
      calc (1 + x) * exp (-x) ≤ exp x * exp (-x) := mul_le_mul_of_nonneg_right (by linarith) hp.le
        _ = 1 := by rw [← exp_add]; simp
    nlinarith
  calc r * exp (-(c / (κ * (α - 1)))) < (α - θ) * exp (-(c / (κ * (α - 1)))) :=
        mul_lt_mul_of_pos_right hrα (exp_pos _)
    _ ≤ (α - θ) * exp (-x) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ α - 1 := h2

#print axioms gint_E_ratio_lt
