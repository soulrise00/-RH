import Mathlib
open Complex intervalIntegral

noncomputable def Vc (s : ℂ) : ℂ := ((2:ℂ) ^ (s + 1) - 3 + (2:ℂ) ^ (-s)) / (s * (s + 1))

lemma icpow (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (r : ℂ) (hr : r ≠ -1) :
    ∫ x in a..b, (x:ℂ) ^ r = ((b:ℂ) ^ (r + 1) - (a:ℂ) ^ (r + 1)) / (r + 1) := by
  apply integral_cpow
  right; refine ⟨hr, ?_⟩
  rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]

lemma cpow_real_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ) :
    (((a * b : ℝ)) : ℂ) ^ z = (a:ℂ) ^ z * (b:ℂ) ^ z := by
  rw [Complex.ofReal_mul]; exact Complex.mul_cpow_ofReal_nonneg ha hb z

/-- Q3a: Mellin transform in X of the kernel v(n/X): for n>0, Re s>0,
 ∫_{n/2}^{n} (2 - n/X) X^{-s-1} dX + ∫_{n}^{2n} (2n/X - 1) X^{-s-1} dX = n^{-s} Vc(s). -/
theorem kernel_mellin (n : ℝ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    (∫ x in (n/2)..n, (2 - (n:ℂ) / x) * (x:ℂ) ^ (-s - 1))
      + (∫ x in n..(2*n), (2 * (n:ℂ) / x - 1) * (x:ℂ) ^ (-s - 1)) = (n:ℂ) ^ (-s) * Vc s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have e : ∀ c : ℂ, ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x ∈ Set.uIcc a b,
      (c / x) * (x:ℂ) ^ (-s - 1) = c * (x:ℂ) ^ (-s - 1 - 1) := by
    intro c a b ha hab x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show (0:ℝ) < x by linarith [hx.1]).ne'
    conv_rhs => rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
    rw [div_eq_mul_inv]; ring
  have h1 : ∀ x ∈ Set.uIcc (n/2) n, (2 - (n:ℂ) / x) * (x:ℂ) ^ (-s - 1)
      = 2 * (x:ℂ) ^ (-s - 1) - (n:ℂ) * (x:ℂ) ^ (-s - 1 - 1) := by
    intro x hx; rw [sub_mul, e _ (n/2) n (by linarith) (by linarith) x hx]
  have h2 : ∀ x ∈ Set.uIcc n (2*n), (2 * (n:ℂ) / x - 1) * (x:ℂ) ^ (-s - 1)
      = 2 * (n:ℂ) * (x:ℂ) ^ (-s - 1 - 1) - (x:ℂ) ^ (-s - 1) := by
    intro x hx; rw [sub_mul, e _ n (2*n) hn (by linarith) x hx]; ring
  have hint : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ r : ℂ, IntervalIntegrable (fun x : ℝ => (x:ℂ) ^ r) MeasureTheory.volume a b := by
    intro a b ha hab r
    apply intervalIntegral.intervalIntegrable_cpow; right
    rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]
  rw [integral_congr h1, integral_congr h2,
    integral_sub ((hint _ _ (by linarith) (by linarith) _).const_mul _) ((hint _ _ (by linarith) (by linarith) _).const_mul _),
    integral_sub ((hint _ _ hn (by linarith) _).const_mul _) (hint _ _ hn (by linarith) _)]
  simp only [integral_const_mul]
  have hr1 : -s - 1 ≠ -1 := by intro h; apply hs0; linear_combination -h
  have hr2 : -s - 1 - 1 ≠ -1 := by intro h; apply hs1; linear_combination -h
  rw [icpow _ _ (by linarith) (by linarith) _ hr1, icpow _ _ (by linarith) (by linarith) _ hr2,
    icpow _ _ hn (by linarith) _ hr1, icpow _ _ hn (by linarith) _ hr2]
  -- rewrite (n/2)^z and (2n)^z
  have hn2 : ((n/2 : ℝ) : ℂ) = ((n * (1/2) : ℝ) : ℂ) := by ring_nf
  have h2n : ((2*n : ℝ) : ℂ) = ((n * 2 : ℝ) : ℂ) := by ring_nf
  rw [hn2, h2n, cpow_real_mul _ _ hn.le (by norm_num), cpow_real_mul _ _ hn.le (by norm_num),
    cpow_real_mul _ _ hn.le (by norm_num), cpow_real_mul _ _ hn.le (by norm_num)]
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : ∀ z : ℂ, (n:ℂ) ^ (z - 1 + 1) = (n:ℂ) ^ z := fun z => by ring_nf
  simp only [sub_add_cancel]
  have hh : ((1/2:ℝ):ℂ) = (2:ℂ)⁻¹ := by push_cast; ring
  have hm1 : ∀ x : ℂ, x ≠ 0 → x ^ (-s - 1) = x ^ (-s) / x := fun x hx => by
    rw [Complex.cpow_sub _ _ hx, Complex.cpow_one]
  have h2c : ((2:ℝ):ℂ) = (2:ℂ) := by norm_num
  rw [hh, h2c, hm1 _ hnc, hm1 _ (by norm_num : (2:ℂ) ≠ 0), hm1 _ (inv_ne_zero (by norm_num : (2:ℂ) ≠ 0)),
    Complex.inv_cpow _ _ (by rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_pos.ne)]
  have hp : (2:ℂ) ^ (-s) = ((2:ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have hp1 : (2:ℂ) ^ (s + 1) = 2 * (2:ℂ) ^ s := by
    rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]; ring
  have hw0 : (2:ℂ) ^ s ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; norm_num
  have hn0 : (n:ℂ) ^ (-s) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  rw [hp]
  unfold Vc
  rw [hp1, hp]
  have hA : -s - 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  have hB : -1 - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  have hC : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hD : -s - 1 + 1 ≠ 0 := by simpa using hC
  have hE : -s - 1 - 1 + 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  field_simp
  ring


open MeasureTheory


noncomputable def vk (u : ℝ) : ℝ := max 0 (min (2 * u - 1) (2 - u))

lemma vk_cont : Continuous vk := by unfold vk; fun_prop

/-- Q3b-1: for n ≥ 2, ∫_{X>1} v(n/X) X^{-s-1} dX = n^{-s} Vc(s)  (Re s > 0). -/
theorem kernel_mellin_Ioi (n : ℝ) (hn : 2 ≤ n) (s : ℂ) (hs : 0 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (vk (n / x) : ℂ) * (x:ℂ) ^ (-s - 1) = (n:ℂ) ^ (-s) * Vc s := by
  have hn0 : 0 < n := by linarith
  set g : ℝ → ℂ := fun x => (vk (n / x) : ℂ) * (x:ℂ) ^ (-s - 1) with hg
  have hzero : ∀ x, 0 < x → (x ≤ n / 2 ∨ 2 * n ≤ x) → vk (n / x) = 0 := by
    intro x hx h
    unfold vk
    apply le_antisymm _ (le_max_left _ _)
    apply max_le le_rfl
    rcases h with h | h
    · have : 2 ≤ n / x := by rw [le_div_iff₀ hx]; linarith
      exact (min_le_right _ _).trans (by linarith)
    · have : n / x ≤ 1 / 2 := by rw [div_le_iff₀ hx]; linarith
      exact (min_le_left _ _).trans (by linarith)
  have hind : Set.EqOn g ((Set.Ioc (n/2) (2*n)).indicator g) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    by_cases hm : x ∈ Set.Ioc (n/2) (2*n)
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hm
      simp only [hg]
      rw [hzero x hx0 (by rcases hm with h | h; left; exact h; right; exact h.le)]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi hind, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])]
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have hcont : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact Complex.continuous_ofReal.continuousAt.comp
        (vk_cont.continuousAt.comp (continuousAt_const.div continuousAt_id hx0.ne'))
    · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne'))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := n) (hcont _ _ (by linarith) (by linarith))
    (hcont _ _ hn0 (by linarith))]
  rw [← kernel_mellin n hn0 s hs]
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : 1 ≤ n / x := by rw [le_div_iff₀ hx0]; linarith [hx.2]
    have h2 : n / x ≤ 2 := by rw [div_le_iff₀ hx0]; linarith [hx.1]
    simp only [hg, vk]
    rw [max_eq_right (by apply le_min <;> linarith), min_eq_right (by linarith)]
    push_cast; ring
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : n / x ≤ 1 := by rw [div_le_iff₀ hx0]; linarith [hx.1]
    have h2 : 1 / 2 ≤ n / x := by rw [le_div_iff₀ hx0]; linarith [hx.2]
    simp only [hg, vk]
    rw [max_eq_right (by apply le_min <;> linarith), min_eq_left (by linarith)]
    push_cast; ring

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms icpow
#print axioms cpow_real_mul
#print axioms kernel_mellin
#print axioms vk_cont
#print axioms kernel_mellin_Ioi
