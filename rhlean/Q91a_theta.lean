import Mathlib
/-! Q91a: MVT bridge from f' monotone to the hypotheses of kl_main (lem:KL).
 θ_n = f(n+1) − f(n) satisfies f'(n) ≤ θ_n ≤ f'(n+1); hence θ monotone, and
 θ_n lies in the range of f' on [n, n+1]. -/

theorem theta_bounds (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hm : Monotone f') (n : ℕ) :
    f' n ≤ f ((n:ℝ)+1) - f n ∧ f ((n:ℝ)+1) - f n ≤ f' ((n:ℝ)+1) := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 (fun x => (hf x).continuousAt)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : (n:ℝ) < (n:ℝ)+1)
    hcont.continuousOn (fun x _ => hf x)
  have h1 : ((n:ℝ)+1) - n = 1 := by ring
  rw [h1, div_one] at hcd
  rw [← hcd]
  exact ⟨hm hc.1.le, hm hc.2.le⟩

theorem theta_monotone (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hm : Monotone f') :
    Monotone (fun n : ℕ => f ((n:ℝ)+1) - f n) := by
  apply monotone_nat_of_le_succ
  intro n
  have a := (theta_bounds f f' hf hm n).2
  have b := (theta_bounds f f' hf hm (n+1)).1
  push_cast at b ⊢
  linarith

theorem theta_antitone (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hm : Antitone f') :
    Antitone (fun n : ℕ => f ((n:ℝ)+1) - f n) := by
  have hf' : ∀ x, HasDerivAt (fun y => -f y) (-f' x) x := fun x => (hf x).neg
  have hm' : Monotone (fun x => -f' x) := fun a b h => neg_le_neg (hm h)
  have := theta_monotone (fun y => -f y) (fun x => -f' x) hf' hm'
  intro a b h
  have := this h
  simp only at this
  linarith

/-- range condition of kl_main: if m+λ ≤ f' ≤ m+1−λ on [N1, N2+1] then θ_n ∈ [m+λ, m+1−λ] for N1 ≤ n ≤ N2. -/
theorem theta_range (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hm : Monotone f')
    (lo hi : ℝ) (N1 N2 : ℕ) (hlo : ∀ x, (N1:ℝ) ≤ x → x ≤ (N2:ℝ)+1 → lo ≤ f' x)
    (hhi : ∀ x, (N1:ℝ) ≤ x → x ≤ (N2:ℝ)+1 → f' x ≤ hi) (n : ℕ) (h1 : N1 ≤ n) (h2 : n ≤ N2) :
    lo ≤ f ((n:ℝ)+1) - f n ∧ f ((n:ℝ)+1) - f n ≤ hi := by
  have hb := theta_bounds f f' hf hm n
  have c1 : (N1:ℝ) ≤ n := by exact_mod_cast h1
  have c2 : (n:ℝ) ≤ N2 := by exact_mod_cast h2
  constructor
  · exact le_trans (hlo n c1 (by linarith)) hb.1
  · exact le_trans hb.2 (hhi ((n:ℝ)+1) (by linarith) (by linarith))

#print axioms theta_range
#print axioms theta_antitone
