import Mathlib
open Filter Topology

/-- Q41d-G3c (i): the exceptional term. If vol(log E_Y) ≤ Y^{-c_E} and ν ≤ κ(α-1) log Y,
  then V (r/b)^ν ≤ (r e^{-c_E/(κ b)} / b)^ν  (b = α - 1). -/
theorem E_term_le (ν : ℕ) (r b κ cE Y V : ℝ) (hr : 0 ≤ r) (hb : 0 < b) (hκ : 0 < κ)
    (hcE : 0 ≤ cE) (hY : 0 < Y) (hV : V ≤ Y ^ (-cE)) (hν : (ν:ℝ) ≤ κ * b * Real.log Y) :
    V * (r/b)^ν ≤ (r * Real.exp (-cE/(κ*b)) / b)^ν := by
  have h1 : Y ^ (-cE) = Real.exp (-cE * Real.log Y) := by
    rw [Real.rpow_def_of_pos hY]; ring_nf
  rw [h1] at hV
  have h2 : Real.exp (-cE * Real.log Y) ≤ Real.exp (-cE/(κ*b)) ^ ν := by
    rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr
    have hkb : 0 < κ * b := mul_pos hκ hb
    have h3 : (ν:ℝ)/(κ*b) ≤ Real.log Y := by rw [div_le_iff₀ hkb]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hcE
    calc -cE * Real.log Y ≤ -(cE * ((ν:ℝ)/(κ*b))) := by linarith
      _ = (ν:ℝ) * (-cE/(κ*b)) := by ring
  have hp : 0 ≤ (r/b)^ν := by positivity
  calc V * (r/b)^ν ≤ Real.exp (-cE/(κ*b)) ^ ν * (r/b)^ν :=
        mul_le_mul_of_nonneg_right (hV.trans h2) hp
    _ = (r * Real.exp (-cE/(κ*b)) / b)^ν := by rw [← mul_pow]; congr 1; ring

/-- Q41d-G3c (ii): if c0 ≤ Σ_i A_i x_i^ν for arbitrarily large ν, with 0 ≤ x_i < 1,
  then c0 ≤ 0. -/
theorem finite_limit {k : ℕ} (c0 : ℝ) (A x : Fin k → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hb : ∀ N : ℕ, ∃ ν ≥ N, c0 ≤ ∑ i, A i * x i ^ ν) : c0 ≤ 0 := by
  by_contra hc
  push_neg at hc
  have ht : Tendsto (fun ν : ℕ => ∑ i, A i * x i ^ ν) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin k))
      (fun i _ => (tendsto_pow_atTop_nhds_zero_of_lt_one (hx0 i) (hx1 i)).const_mul (A i))
    simpa using this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  obtain ⟨ν, hν, hle⟩ := hb N
  linarith [hN ν hν]

/-- Q41d-G3c (iii): the five-term form produced by rescale_step4 + E_term_le. -/
theorem five_term_zero (c0 A1 A2 A3 A4 A5 x1 x2 x3 x4 x5 : ℝ) (hc0 : 0 ≤ c0)
    (h0 : 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ 0 ≤ x4 ∧ 0 ≤ x5)
    (h1 : x1 < 1 ∧ x2 < 1 ∧ x3 < 1 ∧ x4 < 1 ∧ x5 < 1)
    (hb : ∀ N : ℕ, ∃ ν ≥ N,
      c0 ≤ A1 * x1^ν + A2 * x2^ν + A3 * x3^ν + A4 * x4^ν + A5 * x5^ν) : c0 = 0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h0
  obtain ⟨b1, b2, b3, b4, b5⟩ := h1
  have := finite_limit c0 ![A1, A2, A3, A4, A5] ![x1, x2, x3, x4, x5]
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro N; obtain ⟨ν, hν, h⟩ := hb N; exact ⟨ν, hν, by simp [Fin.sum_univ_five]; linarith⟩)
  linarith

#print axioms E_term_le
#print axioms five_term_zero
