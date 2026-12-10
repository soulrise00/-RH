import Mathlib
open Complex Filter Topology

/-- Q41d-2 (i): near an isolated zero of finite order m, h'/h = m/(z-ρ) + G with G analytic at ρ. -/
theorem logderiv_principal_part (h : ℂ → ℂ) (ρ : ℂ) (hh : AnalyticAt ℂ h ρ)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, h z = 0) :
    ∃ m : ℕ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧
      ∀ᶠ z in 𝓝[≠] ρ, deriv h z / h z = (m:ℂ) / (z - ρ) + G z := by
  obtain ⟨n, g, hg, hg0, heq⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  refine ⟨n, fun z => deriv g z / g z, hg.deriv.div hg hg0, ?_⟩
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hga : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ g z := hg.eventually_analyticAt
  have heq2 : ∀ᶠ z in 𝓝 ρ, h =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := by
    filter_upwards [heq.eventually_nhds] with y hy
    exact hy.mono fun x hx => by simpa [smul_eq_mul] using hx
  have hall := (hgne.and (hga.and heq2))
  filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with z ⟨hgz, hgaz, hez⟩ hzρ
  have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hd : deriv h z = (n:ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    rw [hez.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - ρ) ^ n) ((n:ℂ) * (z - ρ) ^ (n - 1)) z := by
      have := (hasDerivAt_pow n (z - ρ)).comp z ((hasDerivAt_id z).sub_const ρ)
      simpa [Function.comp_def] using this
    exact (h1.mul hgaz.differentiableAt.hasDerivAt).deriv
  have hv : h z = (z - ρ) ^ n * g z := by simpa using hez.eq_of_nhds
  rw [hd, hv]
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp



/-- Q41d-2 (ii): the zero is genuine (m ≥ 1) when h ρ = 0. -/
theorem order_pos_of_zero (h : ℂ → ℂ) (ρ : ℂ) (hh : AnalyticAt ℂ h ρ) (h0 : h ρ = 0)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, h z = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧
      ∀ᶠ z in 𝓝[≠] ρ, deriv h z / h z = (m:ℂ) / (z - ρ) + G z := by
  obtain ⟨n, g, hg, hg0, heq⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  obtain ⟨m, G, hG, hev⟩ := logderiv_principal_part h ρ hh hnz
  -- re-derive with the same n: easier to show n ≥ 1 and reuse the construction
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h' | h'
    · subst h'
      have := heq.self_of_nhds
      simp [h0] at this
      exact absurd this.symm hg0
    · exact h'
  refine ⟨n, hn, fun z => deriv g z / g z, hg.deriv.div hg hg0, ?_⟩
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hga : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ g z := hg.eventually_analyticAt
  have heq2 : ∀ᶠ z in 𝓝 ρ, h =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := by
    filter_upwards [heq.eventually_nhds] with y hy
    exact hy.mono fun x hx => by simpa [smul_eq_mul] using hx
  have hall := (hgne.and (hga.and heq2))
  filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with z ⟨hgz, hgaz, hez⟩ hzρ
  have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hd : deriv h z = (n:ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    rw [hez.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - ρ) ^ n) ((n:ℂ) * (z - ρ) ^ (n - 1)) z := by
      have := (hasDerivAt_pow n (z - ρ)).comp z ((hasDerivAt_id z).sub_const ρ)
      simpa [Function.comp_def] using this
    exact (h1.mul hgaz.differentiableAt.hasDerivAt).deriv
  have hv : h z = (z - ρ) ^ n * g z := by simpa using hez.eq_of_nhds
  rw [hd, hv]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp

/-- Q41d-2 (iii): multiplying by V analytic at ρ: V·m/(z−ρ) = mV(ρ)/(z−ρ) + m·dslope V ρ z. -/
theorem mul_principal_part (V : ℂ → ℂ) (ρ z : ℂ) (m : ℂ) (hz : z ≠ ρ) :
    V z * (m / (z - ρ)) = m * V ρ / (z - ρ) + m * dslope V ρ z := by
  rw [dslope_of_ne V hz, slope_def_field]
  have : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  field_simp
  ring

#print axioms order_pos_of_zero
#print axioms mul_principal_part

#print axioms logderiv_principal_part
