import Mathlib
open Real MeasureTheory Set


/-- Q41d-4f: step (4) of thm:Gint, abstract form.  If |c| is bounded by a finite
  combination Σ A_i x_i^n with 0 ≤ x_i < 1 for arbitrarily large n, then c = 0. -/
theorem step4_contradiction {ι : Type*} (s : Finset ι) (A x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i < 1) (c : ℂ)
    (hbound : ∀ N : ℕ, ∃ n ≥ N, ‖c‖ ≤ ∑ i ∈ s, A i * x i ^ n) : c = 0 := by
  have ht : Filter.Tendsto (fun n : ℕ => ∑ i ∈ s, A i * x i ^ n) Filter.atTop (nhds 0) := by
    have : (0:ℝ) = ∑ i ∈ s, A i * 0 := by simp
    rw [this]
    exact tendsto_finsetSum _ fun i hi => (tendsto_pow_atTop_nhds_zero_of_lt_one (hx0 i hi) (hx1 i hi)).const_mul (A i)
  by_contra hne
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
  have hev := (ht.eventually (gt_mem_nhds hpos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨n, hn, hb⟩ := hbound N
  have := hN n hn
  linarith

/-- The four-term instance used in the paper (the last term with exponent n-1 absorbed). -/
theorem step4_four (c : ℂ) (A1 A2 A3 A4 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ 0 < x4) (h1 : x1 < 1 ∧ x2 < 1 ∧ x3 < 1 ∧ x4 < 1)
    (hbound : ∀ N : ℕ, ∃ n ≥ N + 1,
      ‖c‖ ≤ A1 * x1^n + A2 * x2^n + A3 * x3^n + A4 * x4^(n-1)) : c = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := h0
  obtain ⟨b1, b2, b3, b4⟩ := h1
  apply step4_contradiction (Finset.univ : Finset (Fin 4)) ![A1, A2, A3, A4 / x4] ![x1, x2, x3, x4]
  · intro i _; fin_cases i <;> simp <;> linarith
  · intro i _; fin_cases i <;> simp <;> linarith
  · intro N
    obtain ⟨n, hn, hb⟩ := hbound N
    refine ⟨n, by omega, ?_⟩
    have hn1 : n = (n - 1) + 1 := by omega
    have e : A4 * x4^(n-1) = A4 / x4 * x4^n := by
      rw [hn1, pow_succ, Nat.add_sub_cancel]; field_simp
    simp [Fin.sum_univ_four]
    linarith
#print axioms step4_four

