import Mathlib

namespace Q36d
open Finset Filter Topology Set

noncomputable def PsiW (a : ℕ → ℝ) (c : ℝ) : ℝ := ∑ m ∈ range ⌊c⌋₊, a m * (c - ((m:ℝ) + 1))

/-- Ψ is piecewise affine: on [n, n+1], Ψ(c) = Ψ(n) + (c − n)·Σ_{m<n} a m. -/
theorem PsiW_step (a : ℕ → ℝ) {n : ℕ} {c : ℝ} (h1 : (n:ℝ) ≤ c) (h2 : c ≤ n + 1) :
    PsiW a c = PsiW a n + (c - n) * ∑ m ∈ range n, a m := by
  have hc0 : 0 ≤ c := le_trans (Nat.cast_nonneg n) h1
  unfold PsiW
  rw [Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_add_distrib]
  rcases h2.lt_or_eq with h | h
  · have hf : ⌊c⌋₊ = n := by
      rw [Nat.floor_eq_iff hc0]; exact ⟨h1, h⟩
    rw [hf]
    apply Finset.sum_congr rfl; intro m _; ring
  · have hf : ⌊c⌋₊ = n + 1 := by
      rw [h]; exact_mod_cast Nat.floor_natCast (n + 1)
    rw [hf, Finset.sum_range_succ, h]
    have : a n * ((n:ℝ) + 1 - ((n:ℝ) + 1)) = 0 := by ring
    rw [this, add_zero]
    apply Finset.sum_congr rfl; intro m _; ring

theorem sum_log_eq_log_factorial (n : ℕ) :
    ∑ m ∈ range n, Real.log ((m:ℝ) + 1) = Real.log (n.factorial) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    push_cast; ring

/-- Right derivative: Ψ_log has right derivative log ⌊c⌋₊! at every c ≥ 0. -/
theorem PsiW_log_hasDerivWithinAt_Ici {c : ℝ} (hc : 0 ≤ c) :
    HasDerivWithinAt (PsiW (fun m => Real.log ((m:ℝ) + 1))) (Real.log (⌊c⌋₊.factorial)) (Ici c) c := by
  set n := ⌊c⌋₊
  have h1 : (n:ℝ) ≤ c := Nat.floor_le hc
  have h2 : c < n + 1 := Nat.lt_floor_add_one c
  set L : ℝ := ∑ m ∈ range n, Real.log ((m:ℝ) + 1)
  have hlin : HasDerivAt (fun x : ℝ => PsiW (fun m => Real.log ((m:ℝ) + 1)) n + (x - n) * L) L c := by
    have := ((hasDerivAt_id' c).sub_const (n:ℝ)).mul_const L
    simpa using this.const_add (PsiW (fun m => Real.log ((m:ℝ) + 1)) n)
  have hL : L = Real.log (n.factorial) := sum_log_eq_log_factorial n
  rw [← hL]
  refine hlin.hasDerivWithinAt.congr_of_eventuallyEq ?_ (PsiW_step _ h1 h2.le)
  filter_upwards [Ico_mem_nhdsGE h2] with x hx
  exact PsiW_step _ (le_trans h1 hx.1) hx.2.le

/-- Ψ_log is continuous on [0, ∞). -/
theorem PsiW_log_continuousOn : ContinuousOn (PsiW (fun m => Real.log ((m:ℝ) + 1))) (Ici 0) := by
  intro c hc
  have hc0 : (0:ℝ) ≤ c := hc
  set n := ⌊c⌋₊
  have h1 : (n:ℝ) ≤ c := Nat.floor_le hc0
  have h2 : c < n + 1 := Nat.lt_floor_add_one c
  -- right continuity from the right derivative
  have hR : ContinuousWithinAt (PsiW (fun m => Real.log ((m:ℝ) + 1))) (Ici c) c :=
    (PsiW_log_hasDerivWithinAt_Ici hc0).continuousWithinAt
  -- left: on [m, c] with m = ⌈c⌉ - 1 (as ℕ), affine
  have hLft : ContinuousWithinAt (PsiW (fun m => Real.log ((m:ℝ) + 1))) (Iic c) c := by
    rcases h1.lt_or_eq with hlt | heq
    · -- c in (n, n+1): affine on (n, c]
      have hcont : ContinuousAt (fun x : ℝ => PsiW (fun m => Real.log ((m:ℝ) + 1)) n
          + (x - n) * ∑ m ∈ range n, Real.log ((m:ℝ) + 1)) c := by fun_prop
      refine (hcont.continuousWithinAt (s := Iic c)).congr_of_eventuallyEq ?_ (PsiW_step _ h1 h2.le)
      filter_upwards [Ioc_mem_nhdsLE hlt] with x hx
      exact PsiW_step _ hx.1.le (le_trans hx.2 h2.le)
    · -- c = n integer
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · -- c = 0: Iic 0 ∩ Ici 0 = {0}; use the formula on [−1,0]? Ψ(x)=0 for x<1 (floor 0 for 0≤x<1, and x<0 floor 0)
        have hz : ∀ x : ℝ, x < 1 → PsiW (fun m => Real.log ((m:ℝ) + 1)) x = 0 := by
          intro x hx; unfold PsiW
          have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx
          rw [this]; simp
        have hc' : c = 0 := by rw [← heq, h0]; simp
        refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq ?_ (hz c (by linarith))
        filter_upwards [Ioc_mem_nhdsLE (show c - 1 < c by linarith)] with x hx
        exact hz x (by linarith [hx.2])
      · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hk1 : (k:ℝ) < c := by rw [← heq, hk]; push_cast; linarith
        have hk2 : c ≤ (k:ℝ) + 1 := by rw [← heq, hk]; push_cast; linarith
        have hcont : ContinuousAt (fun x : ℝ => PsiW (fun m => Real.log ((m:ℝ) + 1)) k
            + (x - k) * ∑ m ∈ range k, Real.log ((m:ℝ) + 1)) c := by fun_prop
        refine (hcont.continuousWithinAt (s := Iic c)).congr_of_eventuallyEq ?_ (PsiW_step _ hk1.le hk2)
        filter_upwards [Ioc_mem_nhdsLE hk1] with x hx
        exact PsiW_step _ hx.1.le (le_trans hx.2 hk2)
  have := hLft.union hR
  rw [Iic_union_Ici, continuousWithinAt_univ] at this
  exact this.continuousWithinAt

end Q36d

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms Q36d.PsiW_step
#print axioms Q36d.sum_log_eq_log_factorial
#print axioms Q36d.PsiW_log_hasDerivWithinAt_Ici
#print axioms Q36d.PsiW_log_continuousOn
