import Mathlib
open Complex Real

/-- Q4a: reduction of Mathlib's RiemannHypothesis to "no zeros in 1/2 < Re s < 1"
(functional equation riemannZeta_one_sub + Mathlib nonvanishing on Re s ≥ 1). -/
theorem rh_of_no_zeros_strip
    (h : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  have hR : ∀ s : ℂ, 1/2 < s.re → riemannZeta s ≠ 0 := fun s hs => by
    by_cases h1 : s.re < 1
    · exact h s hs h1
    · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1)
  intro s hz htriv _hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set t := 1 - s with ht
    have htre : 1/2 < t.re := by simp [ht]; linarith
    have htpos : 0 < t.re := by linarith
    have ht_nat : ∀ n : ℕ, t ≠ -n := by
      intro n hn; have := congrArg Complex.re hn; simp at this
      linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hz; norm_num at hz
    have ht1 : t ≠ 1 := by
      intro h1; apply hs0; rw [ht] at h1; linear_combination -h1
    have hfe := riemannZeta_one_sub ht_nat ht1
    rw [show 1 - t = s by rw [ht]; ring, hz] at hfe
    have h2 : (2:ℂ) * (2 * π) ^ (-t) ≠ 0 := by
      apply mul_ne_zero two_ne_zero
      intro h0; rw [Complex.cpow_eq_zero_iff] at h0
      exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) h0.1
    have hcos : cos (π * t / 2) = 0 := by
      rcases mul_eq_zero.mp hfe.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h h2
          · exact absurd h (Complex.Gamma_ne_zero_of_re_pos htpos)
        · exact h
      · exact absurd h (hR t htre)
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have htk : t = 2 * k + 1 := by
      apply mul_left_cancel₀ hpi; linear_combination 2 * hk
    have hs' : s = -2 * k := by rw [ht] at htk; linear_combination -htk
    have hkre : (1/2:ℝ) < 2 * k + 1 := by
      have := htre; rw [htk] at this; simpa using this
    have hk1 : (-1:ℤ) < k := by
      have : ((-1:ℤ):ℝ) < k := by push_cast; linarith
      exact_mod_cast this
    rcases (show k = 0 ∨ 1 ≤ k by omega) with h0 | h1
    · apply hs0; rw [hs', h0]; simp
    · apply htriv
      refine ⟨(k-1).toNat, ?_⟩
      have e : (((k-1).toNat : ℤ) : ℂ) = (k:ℂ) - 1 := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      rw [hs']
      have e2 : (((k-1).toNat : ℕ) : ℂ) = (((k-1).toNat : ℤ) : ℂ) := by push_cast; rfl
      rw [e2, e]; ring
  · exact hR s hgt hz

#print axioms rh_of_no_zeros_strip
