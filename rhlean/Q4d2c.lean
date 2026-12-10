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



open ArithmeticFunction

lemma kterm_integrable (n : ℝ) (hn : 2 ≤ n) (s : ℂ) :
    IntegrableOn (fun x : ℝ => (vk (n / x) : ℂ) * (x:ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  have hn0 : 0 < n := by linarith
  have hK : IntegrableOn (fun x : ℝ => (vk (n / x) : ℂ) * (x:ℂ) ^ (-s - 1)) (Set.Icc (n/2) (2*n)) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact Complex.continuous_ofReal.continuousAt.comp
        (vk_cont.continuousAt.comp (continuousAt_const.div continuousAt_id hx0.ne'))
    · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne'))
  apply hK.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro x ⟨hx1, hx2⟩
  have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx1; linarith
  simp only [Set.mem_Icc, not_and_or, not_le] at hx2
  have : vk (n / x) = 0 := by
    unfold vk
    apply le_antisymm _ (le_max_left _ _)
    apply max_le le_rfl
    rcases hx2 with h | h
    · have : 2 < n / x := by rw [lt_div_iff₀ hx0]; linarith
      exact (min_le_right _ _).trans (by linarith)
    · have : n / x < 1 / 2 := by rw [div_lt_iff₀ hx0]; linarith
      exact (min_le_left _ _).trans (by linarith)
  simp [this]

lemma vk_nonneg (u : ℝ) : 0 ≤ vk u := le_max_left _ _

/-- the n-th term F n x = Λ(n) v(n/x) x^{-s-1} -/
noncomputable def Fk (s : ℂ) (n : ℕ) (x : ℝ) : ℂ := (Λ n : ℂ) * ((vk ((n:ℝ) / x) : ℂ) * (x:ℂ) ^ (-s - 1))

lemma Fk_integrable (s : ℂ) (n : ℕ) : IntegrableOn (Fk s n) (Set.Ioi 1) := by
  by_cases hn : 2 ≤ n
  · exact (kterm_integrable n (by exact_mod_cast hn) s).const_mul _
  · have : Λ n = 0 := by
      interval_cases n <;> simp
    have h0 : Fk s n = fun _ => 0 := by funext x; simp [Fk, this]
    rw [h0]; exact MeasureTheory.integrableOn_zero

lemma Fk_integral (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ∫ x in Set.Ioi (1:ℝ), Fk s n x = (Λ n : ℂ) * ((n:ℂ) ^ (-s) * Vc s) := by
  by_cases hn : 2 ≤ n
  · simp only [Fk]
    rw [MeasureTheory.integral_const_mul, kernel_mellin_Ioi n (by exact_mod_cast hn) s hs]
    norm_cast
  · have : Λ n = 0 := by interval_cases n <;> simp
    simp [Fk, this]

lemma Fk_norm (σ : ℝ) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    ((‖Fk (σ:ℂ) n x‖ : ℝ) : ℂ) = Fk (σ:ℂ) n x := by
  have h1 : (x:ℂ) ^ (-(σ:ℂ) - 1) = ((x ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; push_cast; ring_nf
  simp only [Fk, h1]
  rw [show ((Λ n : ℝ) : ℂ) * (((vk (n/x)) : ℂ) * ((x ^ (-σ - 1) : ℝ) : ℂ))
      = (((Λ n) * (vk (n/x) * x ^ (-σ - 1)) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg vonMangoldt_nonneg (mul_nonneg (vk_nonneg _) (Real.rpow_nonneg hx.le _))

/-- Q3b-2: interchange of the von Mangoldt sum with the Mellin integral (Re s > 1). -/
theorem sum_kernel_mellin (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), ∑' n : ℕ, Fk s n x = LSeries (fun n => (Λ n : ℂ)) s * Vc s := by
  have hσ : (1:ℝ) < ((s.re : ℝ) : ℂ).re := by simpa using hs
  -- summability of the norm integrals
  have hnorm : ∀ n : ℕ, ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖ = ∫ x in Set.Ioi (1:ℝ), ‖Fk (s.re:ℂ) n x‖ := by
    intro n
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    simp only [Fk, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  have hreal : ∀ n : ℕ, (((∫ x in Set.Ioi (1:ℝ), ‖Fk (s.re:ℂ) n x‖) : ℝ) : ℂ)
      = (Λ n : ℂ) * ((n:ℂ) ^ (-(s.re:ℂ)) * Vc (s.re:ℂ)) := by
    intro n
    rw [← integral_complex_ofReal, ← Fk_integral (s.re:ℂ) (by simp; linarith) n]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact Fk_norm s.re n x (by have : (1:ℝ) < x := hx; linarith)
  have hsumC : Summable (fun n : ℕ => (Λ n : ℂ) * ((n:ℂ) ^ (-(s.re:ℂ)) * Vc (s.re:ℂ))) := by
    have h := (LSeriesSummable_vonMangoldt hσ).mul_right (Vc (s.re:ℂ))
    refine h.congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_neg, div_eq_mul_inv]; ring
  have hsum : Summable (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) := by
    simp_rw [hnorm]
    rw [← Complex.summable_ofReal]
    simp_rw [hreal]; exact hsumC
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm (fun n => Fk_integrable s n) hsum]
  have hs0 : 0 < s.re := by linarith
  simp_rw [Fk_integral s hs0]
  rw [LSeries, ← tsum_mul_right]
  congr 1; ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_neg, div_eq_mul_inv]; ring

/-- Q3b-2 corollary: = -(ζ'/ζ)(s) · Vc(s). -/
theorem sum_kernel_mellin_zeta (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), ∑' n : ℕ, Fk s n x = -(deriv riemannZeta s / riemannZeta s) * Vc s := by
  rw [sum_kernel_mellin s hs, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div]


lemma Fk_summable_norm (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) := by
  have hσ : (1:ℝ) < ((s.re : ℝ) : ℂ).re := by simpa using hs
  -- summability of the norm integrals
  have hnorm : ∀ n : ℕ, ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖ = ∫ x in Set.Ioi (1:ℝ), ‖Fk (s.re:ℂ) n x‖ := by
    intro n
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    simp only [Fk, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  have hreal : ∀ n : ℕ, (((∫ x in Set.Ioi (1:ℝ), ‖Fk (s.re:ℂ) n x‖) : ℝ) : ℂ)
      = (Λ n : ℂ) * ((n:ℂ) ^ (-(s.re:ℂ)) * Vc (s.re:ℂ)) := by
    intro n
    rw [← integral_complex_ofReal, ← Fk_integral (s.re:ℂ) (by simp; linarith) n]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact Fk_norm s.re n x (by have : (1:ℝ) < x := hx; linarith)
  have hsumC : Summable (fun n : ℕ => (Λ n : ℂ) * ((n:ℂ) ^ (-(s.re:ℂ)) * Vc (s.re:ℂ))) := by
    have h := (LSeriesSummable_vonMangoldt hσ).mul_right (Vc (s.re:ℂ))
    refine h.congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_neg, div_eq_mul_inv]; ring
  have hsum : Summable (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) := by
    simp_rw [hnorm]
    rw [← Complex.summable_ofReal]
    simp_rw [hreal]; exact hsumC
  exact hsum

/-- Q3e-1: the tsum Σ' Fk is integrable on (1,∞). -/
lemma tsum_Fk_integrable (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun x => ∑' n : ℕ, Fk s n x) (Set.Ioi 1) := by
  refine ⟨AEStronglyMeasurable.tsum (fun n => (Fk_integrable s n).aestronglyMeasurable), ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x in Set.Ioi 1, ‖∑' n : ℕ, Fk s n x‖ₑ
      ≤ ∫⁻ x in Set.Ioi 1, ∑' n : ℕ, ‖Fk s n x‖ₑ := lintegral_mono (fun x => eNorm_tsum_le_tsum_eNorm)
    _ = ∑' n : ℕ, ∫⁻ x in Set.Ioi 1, ‖Fk s n x‖ₑ :=
        lintegral_tsum (fun n => (Fk_integrable s n).aestronglyMeasurable.eNorm)
    _ = ∑' n : ℕ, ENNReal.ofReal (∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) := by
        congr 1; ext n; exact (ofReal_integral_norm_eq_lintegral_eNorm (Fk_integrable s n)).symm
    _ = ENNReal.ofReal (∑' n : ℕ, ∫ x in Set.Ioi (1:ℝ), ‖Fk s n x‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun x => norm_nonneg _))
          (Fk_summable_norm s hs)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem mellin_main_term (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (3/4 : ℂ) * (x:ℂ) ^ (-s) = (3/4) / (s - 1) := by
  rw [MeasureTheory.integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) (by norm_num)]
  have h1 : s - 1 ≠ 0 := by
    intro h; have : (s - 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have h2 : -s + 1 ≠ 0 := by intro h; apply h1; linear_combination -h
  simp
  field_simp
  ring

/-- B(x) = Σ_n Λ(n) v(n/x) - (3/4) x. -/
noncomputable def Bfun (x : ℝ) : ℝ := (∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) - 3/4 * x

/-- Q3 (full Mellin identity, Prop 2.4): Re s > 1 ⇒
  ∫_1^∞ B(x) x^{-s-1} dx = -V(s) ζ'/ζ(s) - (3/4)/(s-1). -/
theorem mellin_B (s : ℂ) (hs : 1 < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1)
      = -(deriv riemannZeta s / riemannZeta s) * Vc s - (3/4) / (s - 1) := by
  have hpt : Set.EqOn (fun x : ℝ => (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1))
      (fun x => (∑' n : ℕ, Fk s n x) - (3/4 : ℂ) * (x:ℂ) ^ (-s)) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hcp : (x:ℂ) ^ (-s) = (x:ℂ) * (x:ℂ) ^ (-s - 1) := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hxc, Complex.cpow_one]; ring_nf
    simp only [Bfun, Fk]
    push_cast
    rw [sub_mul, ← tsum_mul_right, hcp]
    congr 1
    · congr 1; ext n; push_cast; ring
    · ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub (tsum_Fk_integrable s hs)
    ((integrableOn_Ioi_cpow_of_lt (a := -s) (by simp; linarith) one_pos).const_mul _),
    sum_kernel_mellin_zeta s hs, mellin_main_term s hs]



/-! ## Q4b: formal statement of G and the nonnegative function used in the Landau step -/

open Filter Topology

/-- Proposition G: B(X) ≤ C √X (log 2X)^a for X ≥ X0. -/
def PropG (C a X0 : ℝ) : Prop := ∀ x : ℝ, X0 ≤ x → Bfun x ≤ C * Real.sqrt x * Real.log (2 * x) ^ a

lemma Bfun_lower (x : ℝ) : -(3/4) * x ≤ Bfun x := by
  unfold Bfun
  have : 0 ≤ ∑' n : ℕ, Λ n * vk ((n:ℝ) / x) :=
    tsum_nonneg (fun n => mul_nonneg vonMangoldt_nonneg (vk_nonneg _))
  linarith

lemma eventually_bound (C a θ : ℝ) (ha : 0 ≤ a) (hθ : 1/2 < θ) :
    ∀ᶠ x in atTop, C * Real.sqrt x * Real.log (2 * x) ^ a ≤ x ^ θ := by
  have hlo := isLittleO_log_rpow_rpow_atTop a (by linarith : 0 < θ - 1/2)
  set K : ℝ := |C| * 2 ^ a + 1 with hKdef
  have hK : 0 < K := by positivity
  have h1 := hlo.bound (by positivity : 0 < 1 / K)
  filter_upwards [h1, eventually_ge_atTop (2:ℝ)] with x hx hx2
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl2 : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_le_log (by norm_num) hx2
    linarith
  have hl2' : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hpow : Real.log (2 * x) ^ a ≤ 2 ^ a * Real.log x ^ a := by
    rw [← Real.mul_rpow (by norm_num) hlogx]
    exact Real.rpow_le_rpow hl2' hl2 ha
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have hsq : Real.sqrt x * x ^ (θ - 1/2) = x ^ θ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; ring_nf
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le _
  calc C * Real.sqrt x * Real.log (2 * x) ^ a
      ≤ |C| * Real.sqrt x * Real.log (2 * x) ^ a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg x))
          (Real.rpow_nonneg hl2' _)
    _ ≤ |C| * Real.sqrt x * (2 ^ a * Real.log x ^ a) := by gcongr
    _ ≤ |C| * Real.sqrt x * (2 ^ a * (1 / K * x ^ (θ - 1/2))) := by gcongr
    _ = (|C| * 2 ^ a / K) * (Real.sqrt x * x ^ (θ - 1/2)) := by ring
    _ ≤ 1 * x ^ θ := by
        rw [hsq]
        apply mul_le_mul_of_nonneg_right _ hxθ
        rw [div_le_one hK]; linarith
    _ = x ^ θ := one_mul _

/-- Q4b: under G (a ≥ 0) and θ > 1/2, there is Y ≥ max(X0,1) with B(x) ≤ x^θ for x ≥ Y. -/
theorem G_eventually_le {C a X0 θ : ℝ} (hG : PropG C a X0) (ha : 0 ≤ a) (hθ : 1/2 < θ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ X0 ≤ Y ∧ ∀ x, Y ≤ x → Bfun x ≤ x ^ θ := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (eventually_bound C a θ ha hθ)
  refine ⟨max (max Y0 X0) 1, le_max_right _ _, (le_max_right _ _).trans (le_max_left _ _), fun x hx => ?_⟩
  have h1 : Y0 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have h2 : X0 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  exact (hG x h2).trans (hY0 x h1)

/-- the Landau function f(x) = 1_{x ≥ Y} (x^θ - B(x)) -/
noncomputable def fLan (Y θ : ℝ) (x : ℝ) : ℝ := if Y ≤ x then x ^ θ - Bfun x else 0

lemma fLan_nonneg {Y θ : ℝ} (hY : ∀ x, Y ≤ x → Bfun x ≤ x ^ θ) (x : ℝ) : 0 ≤ fLan Y θ x := by
  unfold fLan; split_ifs with h
  · linarith [hY x h]
  · exact le_rfl

lemma fLan_le {Y θ : ℝ} (hθ : θ ≤ 1) {x : ℝ} (hx : 1 ≤ x) : fLan Y θ x ≤ 7/4 * x := by
  unfold fLan; split_ifs with h
  · have h1 : x ^ θ ≤ x := by
      calc x ^ θ ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hθ
        _ = x := Real.rpow_one x
    linarith [Bfun_lower x]
  · linarith



/-! ## Q4c-1: measurability of B and of the Landau function -/

lemma vk_continuous : Continuous vk := by
  unfold vk; fun_prop

lemma vk_eq_zero_of_ge {u : ℝ} (hu : 2 ≤ u) : vk u = 0 := by
  unfold vk
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

lemma vk_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : vk u = 0 := by
  unfold vk
  apply max_eq_left
  exact (min_le_left _ _).trans (by linarith)

lemma Bterm_summable (x : ℝ) : Summable (fun n : ℕ => Λ n * vk ((n:ℝ) / x)) := by
  apply summable_of_ne_finset_zero (s := Finset.range (⌈2 * |x|⌉₊ + 1))
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  have hn' : (2 * |x| : ℝ) < n := by
    have h1 : (2 * |x|) ≤ (⌈2 * |x|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * |x|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [vk_eq_zero_of_nonpos, mul_zero]
    exact div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx.le
  · subst hx; rw [div_zero, vk_eq_zero_of_nonpos le_rfl, mul_zero]
  · rw [vk_eq_zero_of_ge, mul_zero]
    rw [abs_of_pos hx] at hn'
    rw [le_div_iff₀ hx]; linarith

lemma Bfun_measurable : Measurable Bfun := by
  have hS : Measurable (fun x : ℝ => ∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) := by
    apply measurable_of_tendsto_metrizable
      (f := fun N (x : ℝ) => ∑ n ∈ Finset.range N, Λ n * vk ((n:ℝ) / x))
    · intro N
      apply Finset.measurable_sum
      intro n _
      exact measurable_const.mul (vk_continuous.measurable.comp (measurable_const.div measurable_id))
    · rw [tendsto_pi_nhds]
      intro x
      exact (Bterm_summable x).hasSum.tendsto_sum_nat
  unfold Bfun
  exact hS.sub (measurable_const.mul measurable_id)

lemma fLan_measurable (Y θ : ℝ) : Measurable (fLan Y θ) := by
  unfold fLan
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_id.pow_const θ).sub Bfun_measurable



/-! ## Q4c-2: Mellin transform of the Landau function -/

lemma B_pt (s : ℂ) : Set.EqOn (fun x : ℝ => (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1))
      (fun x => (∑' n : ℕ, Fk s n x) - (3/4 : ℂ) * (x:ℂ) ^ (-s)) (Set.Ioi 1) := by
  intro x hx
  have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
  have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hcp : (x:ℂ) ^ (-s) = (x:ℂ) * (x:ℂ) ^ (-s - 1) := by
    rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hxc, Complex.cpow_one]; ring_nf
  simp only [Bfun, Fk]
  push_cast
  rw [sub_mul, ← tsum_mul_right, hcp]
  congr 1
  · congr 1; ext n; push_cast; ring
  · ring

lemma B_mellin_integrable (s : ℂ) (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  have h := (tsum_Fk_integrable s hs).sub
    ((integrableOn_Ioi_cpow_of_lt (a := -s) (by simp; linarith) one_pos).const_mul (3/4 : ℂ))
  exact h.congr_fun (B_pt s).symm measurableSet_Ioi

/-- Q4c-2: for Y > 1, θ < Re s, Re s > 1:
  ∫_1^∞ f(x) x^{-s-1} dx = -Y^{θ-s}/(θ-s) + V(s) ζ'/ζ(s) + (3/4)/(s-1) + ∫_1^Y B(x) x^{-s-1} dx. -/
theorem mellin_fLan {Y θ : ℝ} (hY : 1 < Y) (s : ℂ) (hs : 1 < s.re) (hθ : θ < s.re) :
    ∫ x in Set.Ioi (1:ℝ), (fLan Y θ x : ℂ) * (x:ℂ) ^ (-s - 1)
      = -(Y:ℂ) ^ ((θ:ℂ) - s) / ((θ:ℂ) - s) + (deriv riemannZeta s / riemannZeta s) * Vc s
        + (3/4) / (s - 1) + ∫ x in Set.Ioc (1:ℝ) Y, (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1) := by
  set g1 : ℝ → ℂ := fun x => (x:ℂ) ^ ((θ:ℂ) - s - 1) with hg1
  set g2 : ℝ → ℂ := fun x => (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1) with hg2
  have hY0 : (0:ℝ) < Y := by linarith
  have hpt : Set.EqOn (fun x : ℝ => (fLan Y θ x : ℂ) * (x:ℂ) ^ (-s - 1))
      ((Set.Ici Y).indicator (fun x => g1 x - g2 x)) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by have : (1:ℝ) < x := hx; linarith
    have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    by_cases hxY : Y ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici Y from hxY)]
      simp only [fLan, if_pos hxY, hg1, hg2]
      push_cast
      rw [Complex.ofReal_cpow hx0.le, sub_mul, ← Complex.cpow_add _ _ hxc]
      congr 2; ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici Y from hxY)]
      simp [fLan, if_neg hxY]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ici]
  have hset : Set.Ioi (1:ℝ) ∩ Set.Ici Y = Set.Ici Y := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  rw [hset, integral_Ici_eq_integral_Ioi]
  have hi1 : IntegrableOn g1 (Set.Ioi Y) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hY0
  have hi2 : IntegrableOn g2 (Set.Ioi Y) :=
    (B_mellin_integrable s hs).mono_set (Set.Ioi_subset_Ioi hY.le)
  rw [integral_sub hi1 hi2]
  have h1 : ∫ x in Set.Ioi Y, g1 x = -(Y:ℂ) ^ ((θ:ℂ) - s) / ((θ:ℂ) - s) := by
    simp only [hg1]
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) hY0]
    congr 2 <;> ring
  have hsplit : ∫ x in Set.Ioi (1:ℝ), g2 x
      = (∫ x in Set.Ioc (1:ℝ) Y, g2 x) + ∫ x in Set.Ioi Y, g2 x := by
    rw [← setIntegral_union _ measurableSet_Ioi
      ((B_mellin_integrable s hs).mono_set Set.Ioc_subset_Ioi_self) hi2,
      Set.Ioc_union_Ioi_eq_Ioi hY.le]
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.mpr hx')
  have hB : ∫ x in Set.Ioi (1:ℝ), g2 x
      = -(deriv riemannZeta s / riemannZeta s) * Vc s - (3/4) / (s - 1) := mellin_B s hs
  rw [h1]
  linear_combination (-1 : ℂ) * hB + hsplit



/-! ## Q4d-2a: continuation of V ζ'/ζ + (3/4)/(s-1) through s = 1 -/

lemma Vc_one : Vc 1 = 3/4 := by
  unfold Vc
  rw [show (1:ℂ) + 1 = ((2:ℕ):ℂ) by norm_num, Complex.cpow_natCast, Complex.cpow_neg_one]
  norm_num

lemma Vc_differentiableOn : DifferentiableOn ℂ Vc {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  apply DifferentiableAt.differentiableWithinAt
  have hN1 : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ) ^ (z + 1)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.add_const 1) (Or.inl two_ne_zero)
  have hN2 : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ) ^ (-z)) s :=
    DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl two_ne_zero)
  have hN : DifferentiableAt ℂ (fun z : ℂ => (2:ℂ) ^ (z + 1) - 3 + (2:ℂ) ^ (-z)) s :=
    (hN1.sub_const 3).add hN2
  have hD : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  have h0 : s ≠ 0 := by intro h; rw [h] at hs'; simp at hs'
  have h1 : s + 1 ≠ 0 := by
    intro h; have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  exact hN.div hD (mul_ne_zero h0 h1)

lemma dslope_Vc_differentiableOn : DifferentiableOn ℂ (dslope Vc 1) {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [differentiableOn_dslope (hU.mem_nhds (by simp))]
  exact Vc_differentiableOn

lemma logderiv_Z1_differentiableOn {U : Set ℂ} (hU : ∀ s ∈ U, riemannZeta₁ s ≠ 0) :
    DifferentiableOn ℂ (fun s => deriv riemannZeta₁ s / riemannZeta₁ s) U := by
  have hd : Differentiable ℂ (deriv riemannZeta₁) := by
    have := (differentiable_riemannZeta₁.differentiableOn (s := Set.univ)).deriv isOpen_univ
    exact fun z => (this z (Set.mem_univ z)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  exact hd.differentiableOn.div differentiable_riemannZeta₁.differentiableOn hU

/-- Q4d-2a: for s ≠ 1 with riemannZeta₁ s ≠ 0,
  V(s) ζ'/ζ(s) + (3/4)/(s-1) = V(s) Z₁'/Z₁(s) − (dslope V 1)(s). The RHS is holomorphic
  wherever Re s > 0 and Z₁ ≠ 0 (including s = 1). -/
theorem logderiv_split {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta₁ s ≠ 0) :
    Vc s * (deriv riemannZeta s / riemannZeta s) + (3/4) / (s - 1)
      = Vc s * (deriv riemannZeta₁ s / riemannZeta₁ s) - dslope Vc 1 s := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1,
    dslope_of_ne _ hs1, slope_def_field, Vc_one]
  field_simp
  ring

#print axioms logderiv_split
#print axioms dslope_Vc_differentiableOn
#print axioms logderiv_Z1_differentiableOn

open Complex MeasureTheory Set Filter Topology

/-- Q4d-2b: the finite-range Mellin piece I(s) = ∫_{(1,Y]} f(x) x^{-s-1} dx is entire,
for any real measurable f integrable on (1,Y]. -/
noncomputable def Ifin (f : ℝ → ℝ) (Y : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioc (1:ℝ) Y, (f x : ℂ) * (x : ℂ) ^ (-s - 1)

lemma Ifin_pow_le {Y : ℝ} {x : ℝ} (hx : x ∈ Ioc (1:ℝ) Y) {s z : ℂ} (hz : z ∈ Metric.ball s 1) :
    x ^ (-z - 1).re ≤ Y ^ |s.re| := by
  have hx1 : (1:ℝ) < x := hx.1
  have h1 : |z.re - s.re| ≤ ‖z - s‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : ‖z - s‖ < 1 := by simpa [Metric.mem_ball, dist_eq] using hz
  have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
  calc x ^ (-z - 1).re ≤ x ^ |s.re| := by
        apply Real.rpow_le_rpow_of_exponent_le hx1.le
        simp; linarith [neg_abs_le s.re]
    _ ≤ Y ^ |s.re| := Real.rpow_le_rpow (by linarith) hx.2 (abs_nonneg _)

theorem Ifin_hasDerivAt {f : ℝ → ℝ} (hfm : Measurable f) {Y : ℝ} (hY : 1 < Y)
    (hf : IntegrableOn f (Ioc (1:ℝ) Y)) (s : ℂ) :
    HasDerivAt (Ifin f Y)
      (∫ x in Ioc (1:ℝ) Y, (f x : ℂ) * (-(Real.log x : ℂ)) * (x : ℂ) ^ (-s - 1)) s := by
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-z - 1))
      (volume.restrict (Ioc (1:ℝ) Y)) := fun z =>
    (Measurable.mul (by fun_prop) (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-s - 1)) (volume.restrict (Ioc (1:ℝ) Y)) := by
    refine Integrable.mono' (hf.norm.const_mul (Y ^ |s.re|)) (hmeas s) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0, mul_comm]
    exact mul_le_mul_of_nonneg_right (Ifin_pow_le hx (Metric.mem_ball_self one_pos)) (norm_nonneg _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (1:ℝ) Y))
    (F := fun z : ℂ => fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-z - 1))
    (F' := fun z : ℂ => fun x : ℝ => (f x : ℂ) * (-(Real.log x : ℂ)) * (x : ℂ) ^ (-z - 1))
    (x₀ := s) (bound := fun x => (Real.log Y * Y ^ |s.re|) * ‖f x‖) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall hmeas) hint
    ((Measurable.mul (Measurable.mul (by fun_prop) (by fun_prop))
      (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable)
    ?_ (hf.norm.const_mul _) ?_
  · exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx z hz => ?_)
    have hx1 : (1:ℝ) < x := hx.1
    have hx0 : (0:ℝ) < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlogY : Real.log x ≤ Real.log Y := Real.log_le_log hx0 hx.2
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlog0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hp := Ifin_pow_le hx hz
    have : ‖f x‖ * Real.log x * x ^ (-z - 1).re ≤ ‖f x‖ * Real.log Y * Y ^ |s.re| := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlogY (norm_nonneg _)) hp (by positivity)
      exact mul_nonneg (norm_nonneg _) (hlog0.trans hlogY)
    linarith [this, show ‖f x‖ * Real.log Y * Y ^ |s.re| = Real.log Y * Y ^ |s.re| * ‖f x‖ by ring]
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx z _ => ?_)
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    have hx0' : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h := ((hasDerivAt_id z).neg.sub_const 1).const_cpow (c := (x:ℂ)) (Or.inl hx0')
    have hl : Complex.log (x:ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
    have := h.const_mul (f x : ℂ)
    convert this using 1
    · funext y; simp
    · rw [hl]; simp; ring

theorem Ifin_differentiable {f : ℝ → ℝ} (hfm : Measurable f) {Y : ℝ} (hY : 1 < Y)
    (hf : IntegrableOn f (Ioc (1:ℝ) Y)) : Differentiable ℂ (Ifin f Y) :=
  fun s => (Ifin_hasDerivAt hfm hY hf s).differentiableAt

/-- The boundary term -Y^{θ-s}/(θ-s) is holomorphic off s = θ. -/
theorem bdry_differentiableOn (Y θ : ℝ) (hY : 0 < Y) :
    DifferentiableOn ℂ (fun s : ℂ => -((Y:ℂ) ^ ((θ:ℂ) - s)) / ((θ:ℂ) - s)) {s : ℂ | s ≠ θ} := by
  intro s hs
  have hY' : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hd : (θ:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.div _ _ hd
  · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hY') |>.neg
  · exact (differentiableAt_const _).sub differentiableAt_id


/-- Q4d-2c (i): Bfun is integrable on (1,Y]. -/
lemma Bfun_integrableOn_Ioc {Y : ℝ} (hY : 1 < Y) : IntegrableOn Bfun (Ioc (1:ℝ) Y) := by
  have hg := (B_mellin_integrable 2 (by norm_num)).mono_set (show Ioc (1:ℝ) Y ⊆ Ioi 1 from Set.Ioc_subset_Ioi_self)
  refine Integrable.mono' (hg.norm.const_mul (Y ^ 3)) Bfun_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
  have hx0 : (0:ℝ) < x := by linarith [hx.1]
  rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (-(2:ℂ) - 1).re = -3 := by norm_num
  rw [hre]
  have e : x ^ (-3:ℝ) = (x ^ 3)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  rw [e]
  have hx3 : x ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hx0.le hx.2 3
  have hx3p : 0 < x ^ 3 := by positivity
  rw [show Y ^ 3 * (‖Bfun x‖ * (x ^ 3)⁻¹) = ‖Bfun x‖ * (Y ^ 3 / x ^ 3) by ring]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_div hx3p).mpr hx3)

/-- Q4d-2c (ii): the continued Landau right-hand side. -/
noncomputable def Rhat (Y θ : ℝ) (s : ℂ) : ℂ :=
  -((Y:ℂ) ^ ((θ:ℂ) - s)) / ((θ:ℂ) - s)
    + (Vc s * (deriv riemannZeta₁ s / riemannZeta₁ s) - dslope Vc 1 s) + Ifin Bfun Y s

theorem Rhat_differentiableOn {Y θ : ℝ} (hY : 1 < Y) {U : Set ℂ} (hU0 : U ⊆ {s : ℂ | 0 < s.re})
    (hUθ : ∀ s ∈ U, s ≠ (θ:ℂ)) (hUz : ∀ s ∈ U, riemannZeta₁ s ≠ 0) :
    DifferentiableOn ℂ (Rhat Y θ) U := by
  have h1 := (bdry_differentiableOn Y θ (by linarith)).mono (fun s hs => hUθ s hs)
  have h2 := (Vc_differentiableOn.mono hU0).mul (logderiv_Z1_differentiableOn hUz)
  have h3 := dslope_Vc_differentiableOn.mono hU0
  have h4 := (Ifin_differentiable Bfun_measurable hY (Bfun_integrableOn_Ioc hY)).differentiableOn (s := U)
  exact (h1.add (h2.sub h3)).add h4

/-- Q4d-2c (iii): for Re s > 1, Re s > θ, the Mellin integral of fLan equals Rhat. -/
theorem mellin_fLan_eq_Rhat {Y θ : ℝ} (hY : 1 < Y) (s : ℂ) (hs : 1 < s.re) (hθ : θ < s.re) :
    ∫ x in Ioi (1:ℝ), (fLan Y θ x : ℂ) * (x:ℂ) ^ (-s - 1) = Rhat Y θ s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hz : riemannZeta₁ s ≠ 0 := by
    intro h; apply riemannZeta_ne_zero_of_one_le_re hs.le
    rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
  have hsp := logderiv_split hs1 hz
  rw [mellin_fLan hY s hs hθ]
  unfold Rhat Ifin
  linear_combination hsp

#print axioms Bfun_integrableOn_Ioc
#print axioms Rhat_differentiableOn
#print axioms mellin_fLan_eq_Rhat
