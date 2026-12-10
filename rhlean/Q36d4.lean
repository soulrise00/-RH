import Mathlib

section Q32c
open Filter Topology Stirling

lemma log_stirling_telescope {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Real.log (stirlingSeq n) - Real.log (stirlingSeq (n + k)) ≤ 1 / (12 * (n:ℝ)) - 1 / (12 * ((n:ℝ) + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := log_stirlingSeq_sdiff_le (n + k)
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    have e : 1 / (12 * ((n + k : ℕ):ℝ) * (((n + k : ℕ):ℝ) + 1))
        = 1 / (12 * ((n:ℝ) + k)) - 1 / (12 * ((n:ℝ) + ((k + 1 : ℕ):ℝ))) := by
      push_cast; field_simp; ring
    rw [e] at h
    have : n + (k + 1) = n + k + 1 := by ring
    rw [this]
    push_cast at h ⊢
    linarith

/-- Robbins upper bound: log(stirlingSeq n) ≤ log √π + 1/(12n), n ≥ 1 -/
lemma log_stirlingSeq_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (n:ℝ)) := by
  have hlim : Tendsto (fun k : ℕ => Real.log (stirlingSeq n) - Real.log (stirlingSeq (n + k))) atTop
      (𝓝 (Real.log (stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Tendsto (fun k : ℕ => stirlingSeq (n + k)) atTop (𝓝 (Real.sqrt Real.pi)) :=
      tendsto_stirlingSeq_sqrt_pi.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
        (fun b => ⟨b, by omega⟩))
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    exact tendsto_const_nhds.sub (h1.log hpi)
  have hb : ∀ k : ℕ, Real.log (stirlingSeq n) - Real.log (stirlingSeq (n + k)) ≤ 1 / (12 * (n:ℝ)) := by
    intro k
    have := log_stirling_telescope hn k
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ 1 / (12 * ((n:ℝ) + k)) := by positivity
    linarith
  have := le_of_tendsto' hlim hb
  linarith

/-- Q32c: two-sided explicit Stirling, n ≥ 1:
  0 ≤ log n! − (n log n − n + (log n)/2 + log(2π)/2) ≤ 1/(12n). -/
theorem stirling_two_sided {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2 ≤ Real.log (n.factorial) ∧
    Real.log (n.factorial) ≤ (n:ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2 + 1 / (12 * (n:ℝ)) := by
  refine ⟨le_log_factorial_stirling (by omega), ?_⟩
  have hf := log_stirlingSeq_formula n
  have hu := log_stirlingSeq_le hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have e1 : Real.log (2 * (n:ℝ)) = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hn0.ne'
  have e2 : Real.log ((n:ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have e3 : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le]
  have e4 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := Real.log_mul (by norm_num) Real.pi_pos.ne'
  rw [e1, e2] at hf
  rw [e3] at hu
  rw [e4]
  nlinarith [hf, hu]

end Q32c

namespace Q36


/-- φ(n,f) = ∫_0^f (s-1/2)/(n+s) ds in closed form. -/
noncomputable def phi (n f : ℝ) : ℝ := f - (n + 1/2) * Real.log (1 + f / n)

theorem phi_le_zero {n f : ℝ} (hn : 0 < n) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : phi n f ≤ 0 := by
  unfold phi
  rcases hf0.eq_or_lt with h | h
  · subst h; simp
  have ha : 0 < n / f := div_pos hn h
  have hs := Real.hasSum_log_one_add_inv ha
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have hinv : (n / f)⁻¹ = f / n := inv_div n f
  rw [hinv] at h0
  have e : (2:ℝ) * (1 / (2 * ((0:ℕ):ℝ) + 1)) * (1 / (2 * (n / f) + 1)) ^ (2 * 0 + 1) = 2 * f / (2 * n + f) := by
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_one, div_one, mul_one]
    field_simp
  rw [e] at h0
  have key : f ≤ (n + 1/2) * (2 * f / (2 * n + f)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have := mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ n + 1/2)
  linarith

theorem phi_ge {n f : ℝ} (hn : 0 < n) (hf0 : 0 ≤ f) : -(1 / (8 * n)) ≤ phi n f := by
  unfold phi
  set u : ℝ := (f + 1 / (8 * n)) / (n + 1/2) with hu
  have hu0 : 0 ≤ u := by positivity
  have hpoly : 1 + f / n ≤ 1 + u + u ^ 2 / 2 := by
    have iden : (1 + u + u ^ 2 / 2) - (1 + f / n) = (4 * n * (2 * f - 1) - 1) ^ 2 / (32 * n ^ 2 * (2 * n + 1) ^ 2) := by
      rw [hu]; field_simp; ring
    have : 0 ≤ (4 * n * (2 * f - 1) - 1) ^ 2 / (32 * n ^ 2 * (2 * n + 1) ^ 2) := by positivity
    linarith
  have hexp := Real.quadratic_le_exp_of_nonneg hu0
  have hlog : Real.log (1 + f / n) ≤ u := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith
  have := mul_le_mul_of_nonneg_left hlog (by linarith : (0:ℝ) ≤ n + 1/2)
  have hu' : (n + 1/2) * u = f + 1 / (8 * n) := by
    rw [hu]; field_simp
  linarith

/-- Two-sided bound used in lem:lattice part 2: -1/(8n) ≤ ∫_0^f (s-1/2)/(n+s) ds ≤ 0. -/
theorem phi_bounds {n f : ℝ} (hn : 0 < n) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    -(1 / (8 * n)) ≤ phi n f ∧ phi n f ≤ 0 := ⟨phi_ge hn hf0, phi_le_zero hn hf0 hf1⟩


/-- Q36b: Stirling remainder at real t = n + f, n ≥ 1, f ∈ [0,1):
  log n! = t log t − t + ½ log 2π − (f − ½) log t + R(t), with |R(t)| ≤ 1/(8n) ≤ 1/(4t). -/
theorem R_bound {n : ℕ} (hn : 1 ≤ n) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    |Real.log (n.factorial) - (((n:ℝ) + f) * Real.log ((n:ℝ) + f) - ((n:ℝ) + f)
        + Real.log (2 * Real.pi) / 2 - (f - 1/2) * Real.log ((n:ℝ) + f))| ≤ 1 / (8 * (n:ℝ))
    ∧ 1 / (8 * (n:ℝ)) ≤ 1 / (4 * ((n:ℝ) + f)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hS := stirling_two_sided hn
  have hP := phi_bounds hn0 hf0 hf1.le
  have hlog : Real.log (1 + f / n) = Real.log ((n:ℝ) + f) - Real.log n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    congr 1; field_simp
  unfold phi at hP
  rw [hlog] at hP
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    have h12 : 1 / (12 * (n:ℝ)) ≤ 1 / (8 * (n:ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    constructor <;> nlinarith [hS.1, hS.2, hP.1, hP.2]
  · apply one_div_le_one_div_of_le (by positivity)
    linarith

end Q36

namespace Q36c
open Filter Topology Set

/-- B3(x)/6 and B2(x)/2 as polynomials. -/
noncomputable def Q3 (x : ℝ) : ℝ := (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x) / 6
noncomputable def Q2 (x : ℝ) : ℝ := (x ^ 2 - x) / 2 + 1 / 12
/-- periodic Bernoulli functions P3, P2 -/
noncomputable def P3 (t : ℝ) : ℝ := Q3 (Int.fract t)
noncomputable def P2 (t : ℝ) : ℝ := Q2 (Int.fract t)

theorem Q3_hasDerivAt (x : ℝ) : HasDerivAt Q3 (Q2 x) x := by
  unfold Q3 Q2
  have h := ((((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (3/2))).add
    ((hasDerivAt_id x).const_mul (1/2))).div_const 6)
  convert h using 1
  · funext y; simp
  · simp; ring

theorem P2_abs_le (t : ℝ) : |P2 t| ≤ 1 / 12 := by
  unfold P2 Q2
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  rw [abs_le]; constructor <;> nlinarith

theorem P3_abs_le (t : ℝ) : |P3 t| ≤ 241 / 30000 := by
  unfold P3 Q3
  set x := Int.fract t
  have h0 : 0 ≤ x := Int.fract_nonneg t
  have h1 : x < 1 := Int.fract_lt_one t
  rw [abs_le]; constructor
  · nlinarith [sq_nonneg (x - 7887/10000), mul_nonneg h0 (sq_nonneg (x - 7887/10000)),
      mul_nonneg (sub_nonneg.2 h1.le) (sq_nonneg (x - 7887/10000))]
  · nlinarith [sq_nonneg (x - 2113/10000), mul_nonneg h0 (sq_nonneg (x - 2113/10000)),
      mul_nonneg (sub_nonneg.2 h1.le) (sq_nonneg (x - 2113/10000))]

/-- on (m, m+1], P3 s = Q3 (s - m) and P2 s = Q2 (s - m) (endpoint: Q(0) = Q(1)). -/
theorem fract_Ioc {m : ℤ} {s : ℝ} (h1 : (m:ℝ) < s) (h2 : s ≤ m + 1) :
    P3 s = Q3 (s - m) ∧ P2 s = Q2 (s - m) := by
  rcases h2.lt_or_eq with h | h
  · have : Int.fract s = s - m := by
      rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, m, by ring⟩
    unfold P3 P2; rw [this]; exact ⟨rfl, rfl⟩
  · have : Int.fract s = 0 := by
      rw [Int.fract_eq_iff]; exact ⟨le_refl _, by norm_num, m + 1, by rw [h]; push_cast; ring⟩
    unfold P3 P2 Q3 Q2; rw [this, h]; constructor <;> ring

theorem fract_Ico {m : ℤ} {s : ℝ} (h1 : (m:ℝ) ≤ s) (h2 : s < m + 1) :
    P3 s = Q3 (s - m) ∧ P2 s = Q2 (s - m) := by
  have : Int.fract s = s - m := by
    rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, m, by ring⟩
  unfold P3 P2; rw [this]; exact ⟨rfl, rfl⟩

/-- Q36c-1: P3 is differentiable everywhere with derivative P2 (incl. at integers). -/
theorem P3_hasDerivAt (t : ℝ) : HasDerivAt P3 (P2 t) t := by
  set k : ℤ := ⌊t⌋
  set k' : ℤ := ⌈t⌉ - 1
  have hk1 : (k:ℝ) ≤ t := Int.floor_le t
  have hk2 : t < k + 1 := Int.lt_floor_add_one t
  have hk'1 : (k':ℝ) < t := by
    have := Int.ceil_lt_add_one t; simp only [k', Int.cast_sub, Int.cast_one]; linarith
  have hk'2 : t ≤ (k':ℝ) + 1 := by
    have := Int.le_ceil t; simp only [k', Int.cast_sub, Int.cast_one]; linarith
  -- right
  have hR : HasDerivWithinAt P3 (P2 t) (Ici t) t := by
    have h := ((Q3_hasDerivAt (t - k)).comp t ((hasDerivAt_id t).sub_const (k:ℝ))).hasDerivWithinAt (s := Ici t)
    have e2 : P2 t = Q2 (t - k) := (fract_Ico hk1 hk2).2
    rw [e2]
    refine HasDerivWithinAt.congr_of_eventuallyEq (by simpa using h) ?_ (fract_Ico hk1 hk2).1
    filter_upwards [Ico_mem_nhdsGE hk2] with s hs
    exact (fract_Ico (le_trans hk1 hs.1) hs.2).1
  have hL : HasDerivWithinAt P3 (P2 t) (Iic t) t := by
    have h := ((Q3_hasDerivAt (t - k')).comp t ((hasDerivAt_id t).sub_const (k':ℝ))).hasDerivWithinAt (s := Iic t)
    have e2 : P2 t = Q2 (t - k') := (fract_Ioc hk'1 hk'2).2
    rw [e2]
    refine HasDerivWithinAt.congr_of_eventuallyEq (by simpa using h) ?_ (fract_Ioc hk'1 hk'2).1
    filter_upwards [Ioc_mem_nhdsLE hk'1] with s hs
    exact (fract_Ioc hs.1 (le_trans hs.2 hk'2)).1
  have := hL.union hR
  rw [Iic_union_Ici] at this
  exact this.hasDerivAt univ_mem

end Q36c

namespace Q36c
open Filter Topology Set MeasureTheory

theorem Q2_cont : Continuous Q2 := by unfold Q2; fun_prop
theorem Q3_cont : Continuous Q3 := by unfold Q3; fun_prop

theorem P2_cont : Continuous P2 := by
  have h := ContinuousOn.comp_fract (s := fun x : ℝ => x) (f := fun (_ : ℝ) (y : ℝ) => Q2 y)
    ((Q2_cont.comp continuous_snd).continuousOn) continuous_id (by intro _; unfold Q2; norm_num)
  exact h

theorem P3_cont : Continuous P3 := by
  have h := ContinuousOn.comp_fract (s := fun x : ℝ => x) (f := fun (_ : ℝ) (y : ℝ) => Q3 y)
    ((Q3_cont.comp continuous_snd).continuousOn) continuous_id (by intro _; unfold Q3; norm_num)
  exact h

/-- Q36c-2: for 0 < a ≤ b, |∫_a^b P2(t)/t dt| ≤ 2·(241/30000)/a. -/
theorem integral_P2_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, P2 t / t| ≤ 2 * (241 / 30000) / a := by
  set M : ℝ := 241 / 30000
  have hpos : ∀ x ∈ uIcc a b, 0 < x := by
    intro x hx; rw [uIcc_of_le hab] at hx; linarith [hx.1]
  have hsub : uIcc a b ⊆ {x : ℝ | x ≠ 0} := fun x hx => (hpos x hx).ne'
  -- FTC for F = P3/t
  have hF : ∀ x ∈ uIcc a b, HasDerivAt (fun t => P3 t / t) (P2 x / x - P3 x / x ^ 2) x := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have := (P3_hasDerivAt x).div (hasDerivAt_id' x) hx0
    convert this using 1
    field_simp
    try ring
  have cont1 : ContinuousOn (fun t => P2 t / t) (uIcc a b) :=
    P2_cont.continuousOn.div continuousOn_id (fun x hx => (hpos x hx).ne')
  have cont2 : ContinuousOn (fun t => P3 t / t ^ 2) (uIcc a b) :=
    P3_cont.continuousOn.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have i1 := cont1.intervalIntegrable (μ := volume)
  have i2 := cont2.intervalIntegrable (μ := volume)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2] at hftc
  -- ∫ M/t² = M(1/a − 1/b)
  have hG : ∀ x ∈ uIcc a b, HasDerivAt (fun t => -M / t) (M / x ^ 2) x := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have := (hasDerivAt_id x).inv hx0
    have := this.const_mul (-M)
    convert this using 1
    · funext t; simp [div_eq_mul_inv]
    · try simp
      field_simp
      try ring
  have cont3 : ContinuousOn (fun t => M / t ^ 2) (uIcc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have i3 := cont3.intervalIntegrable (μ := volume)
  have hM := intervalIntegral.integral_eq_sub_of_hasDerivAt hG i3
  have up : ∫ t in a..b, P3 t / t ^ 2 ≤ ∫ t in a..b, M / t ^ 2 := by
    apply intervalIntegral.integral_mono_on hab i2 i3
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_le.1 (P3_abs_le x)).2
  have lo : -(∫ t in a..b, M / t ^ 2) ≤ ∫ t in a..b, P3 t / t ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hab i3.neg i2
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    show -(M / x ^ 2) ≤ P3 x / x ^ 2
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_le.1 (P3_abs_le x)).1
  have hb0 : 0 < b := by linarith
  have e3a := abs_le.1 (P3_abs_le a)
  have e3b := abs_le.1 (P3_abs_le b)
  have qa : |P3 a / a| ≤ M / a := by
    rw [abs_div, abs_of_pos ha]; exact div_le_div_of_nonneg_right (P3_abs_le a) ha.le
  have qb : |P3 b / b| ≤ M / b := by
    rw [abs_div, abs_of_pos hb0]; exact div_le_div_of_nonneg_right (P3_abs_le b) hb0.le
  have hMv : (-M / b) - (-M / a) = M / a - M / b := by ring
  rw [hMv] at hM
  have hMb : 0 ≤ M / b := by positivity
  have h2 : 2 * M / a = M / a + M / a := by ring
  rw [h2, abs_le]
  have qa' := abs_le.1 qa
  have qb' := abs_le.1 qb
  constructor <;> linarith

end Q36c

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

namespace Q36d2
open Filter Topology Set Q36c Q36d

noncomputable def mainPsi (c : ℝ) : ℝ :=
  c ^ 2 / 2 * Real.log c - 3 / 4 * c ^ 2 + 3 / 4 + Real.log (2 * Real.pi) / 2 * (c - 1)

noncomputable def Gerr (c : ℝ) : ℝ :=
  PsiW (fun m => Real.log ((m:ℝ) + 1)) c - mainPsi c + P2 c * Real.log c

/-- R(t) as in Q36b: log ⌊t⌋! − (t log t − t + ½ log 2π − (fract t − ½) log t). -/
noncomputable def Rst (t : ℝ) : ℝ :=
  Real.log (⌊t⌋₊.factorial) - (t * Real.log t - t + Real.log (2 * Real.pi) / 2
    - (Int.fract t - 1 / 2) * Real.log t)

theorem Q2_hasDerivAt (x : ℝ) : HasDerivAt Q2 (x - 1 / 2) x := by
  unfold Q2
  have h := ((((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).div_const 2).add_const (1 / 12 : ℝ))
  convert h using 1
  · funext y; simp
  · simp; ring

theorem P2_hasDerivWithinAt_Ici (c : ℝ) :
    HasDerivWithinAt P2 (Int.fract c - 1 / 2) (Ici c) c := by
  set k : ℤ := ⌊c⌋
  have hk1 : (k:ℝ) ≤ c := Int.floor_le c
  have hk2 : c < k + 1 := Int.lt_floor_add_one c
  have hfr : Int.fract c = c - k := rfl
  have h := ((Q2_hasDerivAt (c - k)).comp c ((hasDerivAt_id c).sub_const (k:ℝ))).hasDerivWithinAt (s := Ici c)
  rw [hfr]
  refine HasDerivWithinAt.congr_of_eventuallyEq (by simpa using h) ?_ (fract_Ico hk1 hk2).2
  filter_upwards [Ico_mem_nhdsGE hk2] with s hs
  exact (fract_Ico (le_trans hk1 hs.1) hs.2).2

theorem mainPsi_hasDerivAt {c : ℝ} (hc : 0 < c) :
    HasDerivAt mainPsi (c * Real.log c - c + Real.log (2 * Real.pi) / 2) c := by
  unfold mainPsi
  have hl := Real.hasDerivAt_log hc.ne'
  have h1 := (((hasDerivAt_pow 2 c).div_const 2).mul hl)
  have h2 := ((hasDerivAt_pow 2 c).const_mul (3 / 4 : ℝ))
  have h3 := (((hasDerivAt_id c).sub_const (1:ℝ)).const_mul (Real.log (2 * Real.pi) / 2))
  have h := ((h1.sub h2).add_const (3 / 4 : ℝ)).add h3
  convert h using 1
  · funext y; simp
  · simp; field_simp; ring

/-- Q36d-2: for c ≥ 1 (indeed c > 0), the right derivative of
  G(c) = Ψ(c) − main(c) + P2(c) log c is R(c) + P2(c)/c. -/
theorem Gerr_hasDerivWithinAt_Ici {c : ℝ} (hc : 0 < c) :
    HasDerivWithinAt Gerr (Rst c + P2 c / c) (Ici c) c := by
  have hPsi := PsiW_log_hasDerivWithinAt_Ici hc.le
  have hM := (mainPsi_hasDerivAt hc).hasDerivWithinAt (s := Ici c)
  have hP := (P2_hasDerivWithinAt_Ici c).mul ((Real.hasDerivAt_log hc.ne').hasDerivWithinAt (s := Ici c))
  have h := (hPsi.sub hM).add hP
  unfold Gerr Rst
  convert h using 1
  field_simp
  ring

end Q36d2

namespace Q36d3
open Filter Topology Set MeasureTheory Q36c Q36d Q36d2

theorem Rst_abs_le {t : ℝ} (ht : 1 ≤ t) : |Rst t| ≤ 1 / (4 * t) := by
  have ht0 : 0 ≤ t := by linarith
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hfr : Int.fract t = t - (⌊t⌋₊ : ℝ) := by
    rw [natCast_floor_eq_intCast_floor ht0]; rfl
  have hf0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have hf1 : Int.fract t < 1 := Int.fract_lt_one t
  have hb := Q36.R_bound hn hf0 hf1
  have ht' : (⌊t⌋₊ : ℝ) + Int.fract t = t := by rw [hfr]; ring
  rw [ht'] at hb
  unfold Rst
  exact le_trans hb.1 hb.2

theorem g_cont : ContinuousOn (fun t : ℝ => P2 t / t) (Ioi 0) :=
  P2_cont.continuousOn.div continuousOn_id (fun x hx => (ne_of_gt hx))

theorem intP2_hasDerivAt {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun v => ∫ t in a..v, P2 t / t) (P2 u / u) u := by
  have hsub : uIcc a u ⊆ Ioi 0 := by
    intro x hx; rcases le_total a u with h | h
    · rw [uIcc_of_le h] at hx; exact lt_of_lt_of_le ha hx.1
    · rw [uIcc_of_ge h] at hx; exact lt_of_lt_of_le hu hx.1
  have hint : IntervalIntegrable (fun t : ℝ => P2 t / t) volume a u :=
    (g_cont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => P2 t / t) (𝓝 u) volume :=
    g_cont.stronglyMeasurableAtFilter isOpen_Ioi u hu
  have hc : ContinuousAt (fun t : ℝ => P2 t / t) u :=
    g_cont.continuousAt (isOpen_Ioi.mem_nhds hu)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hc

theorem Gerr_continuousOn : ContinuousOn Gerr (Ici 1) := by
  unfold Gerr
  have h1 : ContinuousOn (PsiW (fun m => Real.log ((m:ℝ) + 1))) (Ici 1) :=
    PsiW_log_continuousOn.mono (fun x (hx : (1:ℝ) ≤ x) => show (0:ℝ) ≤ x by linarith)
  have h2 : ContinuousOn mainPsi (Ici 1) := fun x (hx : (1:ℝ) ≤ x) =>
    (mainPsi_hasDerivAt (by linarith : (0:ℝ) < x)).continuousAt.continuousWithinAt
  have h3 : ContinuousOn (fun c => P2 c * Real.log c) (Ici 1) :=
    P2_cont.continuousOn.mul (Real.continuousOn_log.mono (fun x (hx : (1:ℝ) ≤ x) =>
      show x ≠ 0 by (intro h; rw [h] at hx; norm_num at hx)))
  exact (h1.sub h2).add h3

/-- Q36d-3: for 1 ≤ a ≤ x,  |G(x) − G(a) − ∫_a^x P2(t)/t dt| ≤ ¼ log(x/a). -/
theorem Gerr_increment {a x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    |Gerr x - Gerr a - ∫ t in a..x, P2 t / t| ≤ (Real.log x - Real.log a) / 4 := by
  have ha0 : 0 < a := by linarith
  set f : ℝ → ℝ := fun v => Gerr v - Gerr a - ∫ t in a..v, P2 t / t
  set B : ℝ → ℝ := fun v => (Real.log v - Real.log a) / 4
  have hpos : ∀ v ∈ Icc a x, 0 < v := fun v hv => lt_of_lt_of_le ha0 hv.1
  have hfc : ContinuousOn f (Icc a x) := by
    have hG : ContinuousOn Gerr (Icc a x) := Gerr_continuousOn.mono (fun v hv => le_trans ha hv.1)
    have hI : ContinuousOn (fun v => ∫ t in a..v, P2 t / t) (Icc a x) := fun v hv =>
      (intP2_hasDerivAt ha0 (hpos v hv)).continuousAt.continuousWithinAt
    exact (hG.sub continuousOn_const).sub hI
  have hf' : ∀ v ∈ Ico a x, HasDerivWithinAt f (Rst v) (Ici v) v := by
    intro v hv
    have hv0 : 0 < v := lt_of_lt_of_le ha0 hv.1
    have h := ((Gerr_hasDerivWithinAt_Ici hv0).sub_const (Gerr a)).sub
      (intP2_hasDerivAt ha0 hv0).hasDerivWithinAt
    convert h using 1; ring
  have hBc : ContinuousOn B (Icc a x) := fun v hv =>
    (((Real.continuousAt_log (hpos v hv).ne').sub continuousAt_const).div_const 4).continuousWithinAt
  have hB' : ∀ v ∈ Ico a x, HasDerivWithinAt B (1 / (4 * v)) (Ici v) v := by
    intro v hv
    have hv0 : 0 < v := lt_of_lt_of_le ha0 hv.1
    have h := (((Real.hasDerivAt_log hv0.ne').sub_const (Real.log a)).div_const 4).hasDerivWithinAt (s := Ici v)
    convert h using 1; field_simp
  have hfa : ‖f a‖ ≤ B a := by simp [f, B]
  have bound : ∀ v ∈ Ico a x, ‖Rst v‖ ≤ 1 / (4 * v) := fun v hv =>
    by rw [Real.norm_eq_abs]; exact Rst_abs_le (le_trans ha hv.1)
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hfc hf' hfa hBc hB' bound
    (show x ∈ Icc a x from ⟨hax, le_refl x⟩)
  simpa [f, B, Real.norm_eq_abs] using this

end Q36d3

namespace Q36d4
open Q36c Q36d Q36d2 Q36d3

noncomputable def PsiL (c : ℝ) : ℝ := PsiW (fun m => Real.log ((m:ℝ) + 1)) c

theorem PsiL_eq (c : ℝ) : PsiL c = mainPsi c - P2 c * Real.log c + Gerr c := by
  unfold PsiL Gerr; ring

theorem main_comb {y : ℝ} (hy : 0 < y) :
    2 * mainPsi (y / 2) - 3 * mainPsi y + mainPsi (2 * y)
      = y ^ 2 * (3 / 4 * Real.log y + (7 / 4 * Real.log 2 - 9 / 8)) := by
  unfold mainPsi
  have h1 : Real.log (y / 2) = Real.log y - Real.log 2 := Real.log_div hy.ne' (by norm_num)
  have h2 : Real.log (2 * y) = Real.log 2 + Real.log y := Real.log_mul (by norm_num) hy.ne'
  rw [h1, h2]; ring

/-- Lemma lattice, part 2 (y ≥ 2), Lean form:
  |2Ψ(y/2) − 3Ψ(y) + Ψ(2y) − y²(I0 log y + I1)| ≤ ½ log y + ⅔ log 2 + 10·(241/30000)/y,
  with I0 = 3/4, I1 = 7/4 log 2 − 9/8. Dividing by y² gives the paper's bound for r_log. -/
theorem rlog_bound {y : ℝ} (hy : 2 ≤ y) :
    |2 * PsiL (y / 2) - 3 * PsiL y + PsiL (2 * y)
        - y ^ 2 * (3 / 4 * Real.log y + (7 / 4 * Real.log 2 - 9 / 8))|
      ≤ Real.log y / 2 + 2 / 3 * Real.log 2 + 10 * (241 / 30000) / y := by
  have hy0 : 0 < y := by linarith
  have hh : 1 ≤ y / 2 := by linarith
  rw [PsiL_eq, PsiL_eq, PsiL_eq]
  have hm := main_comb hy0
  have h1 : Real.log (y / 2) = Real.log y - Real.log 2 := Real.log_div hy0.ne' (by norm_num)
  have h2 : Real.log (2 * y) = Real.log 2 + Real.log y := Real.log_mul (by norm_num) hy0.ne'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlh : 0 ≤ Real.log (y / 2) := Real.log_nonneg hh
  -- Gerr increments
  have e1 := Gerr_increment hh (by linarith : y / 2 ≤ y)
  have e2 := Gerr_increment (by linarith : (1:ℝ) ≤ y) (by linarith : y ≤ 2 * y)
  have i1 := integral_P2_div_le (by linarith : 0 < y / 2) (by linarith : y / 2 ≤ y)
  have i2 := integral_P2_div_le hy0 (by linarith : y ≤ 2 * y)
  rw [h1] at e1 hlh; rw [h2] at e2
  -- P2 bracket
  have p1 := P2_abs_le (y / 2); have p2 := P2_abs_le y; have p3 := P2_abs_le (2 * y)
  rw [h1, h2]
  set I1 := ∫ t in y / 2..y, P2 t / t
  set I2 := ∫ t in y..2 * y, P2 t / t
  set A := P2 (y / 2); set B := P2 y; set C := P2 (2 * y)
  set L := Real.log y; set l := Real.log 2
  have hL : 0 ≤ L := by linarith
  -- abs bounds on products
  have q1 : |2 * A * (L - l)| ≤ 2 * (L - l) / 12 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hlh]; norm_num; nlinarith [abs_nonneg A]
  have q2 : |3 * B * L| ≤ 3 * L / 12 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hL]; norm_num; nlinarith [abs_nonneg B]
  have q3 : |C * (l + L)| ≤ (l + L) / 12 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ l + L)]; nlinarith [abs_nonneg C]
  have hi1 : 2 * (241 / 30000) / (y / 2) = 4 * (241 / 30000) / y := by field_simp; ring
  rw [hi1] at i1
  have key : 2 * (mainPsi (y / 2) - A * (L - l) + Gerr (y / 2)) - 3 * (mainPsi y - B * L + Gerr y)
      + (mainPsi (2 * y) - C * (l + L) + Gerr (2 * y)) - y ^ 2 * (3 / 4 * L + (7 / 4 * l - 9 / 8))
      = -(2 * A * (L - l)) + 3 * B * L - C * (l + L)
        - 2 * (Gerr y - Gerr (y / 2) - I1) + (Gerr (2 * y) - Gerr y - I2) - 2 * I1 + I2 := by
    linarith [hm]
  rw [key]
  have e2' : |Gerr (2 * y) - Gerr y - I2| ≤ l / 4 := by
    have h : (l + L - L) / 4 = l / 4 := by ring
    linarith [e2, h]
  have tri : ∀ a b c d e f g : ℝ, |-a + b - c - 2 * d + e - 2 * f + g|
      ≤ |a| + |b| + |c| + 2 * |d| + |e| + 2 * |f| + |g| := by
    intro a b c d e f g
    calc |-a + b - c - 2 * d + e - 2 * f + g|
        ≤ |-a + b - c - 2 * d + e - 2 * f| + |g| := abs_add_le _ _
      _ ≤ |-a + b - c - 2 * d + e| + |2 * f| + |g| := by gcongr; exact abs_sub _ _
      _ ≤ |-a + b - c - 2 * d| + |e| + |2 * f| + |g| := by gcongr; exact abs_add_le _ _
      _ ≤ |-a + b - c| + |2 * d| + |e| + |2 * f| + |g| := by gcongr; exact abs_sub _ _
      _ ≤ |-a + b| + |c| + |2 * d| + |e| + |2 * f| + |g| := by gcongr; exact abs_sub _ _
      _ ≤ |-a| + |b| + |c| + |2 * d| + |e| + |2 * f| + |g| := by gcongr; exact abs_add_le _ _
      _ = |a| + |b| + |c| + 2 * |d| + |e| + 2 * |f| + |g| := by
          rw [abs_neg, abs_mul, abs_mul]; norm_num
  refine le_trans (tri _ _ _ _ _ _ _) ?_
  have : 10 * (241 / 30000) / y = 4 * (241 / 30000) / y * 2 + 2 * (241 / 30000) / y := by ring
  rw [this]
  linarith
end Q36d4

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms log_stirling_telescope
#print axioms log_stirlingSeq_le
#print axioms stirling_two_sided
#print axioms Q36.phi_le_zero
#print axioms Q36.phi_ge
#print axioms Q36.phi_bounds
#print axioms Q36.R_bound
#print axioms Q36c.Q3_hasDerivAt
#print axioms Q36c.P2_abs_le
#print axioms Q36c.P3_abs_le
#print axioms Q36c.fract_Ioc
#print axioms Q36c.fract_Ico
#print axioms Q36c.P3_hasDerivAt
#print axioms Q36c.Q2_cont
#print axioms Q36c.Q3_cont
#print axioms Q36c.P2_cont
#print axioms Q36c.P3_cont
#print axioms Q36c.integral_P2_div_le
#print axioms Q36d.PsiW_step
#print axioms Q36d.sum_log_eq_log_factorial
#print axioms Q36d.PsiW_log_hasDerivWithinAt_Ici
#print axioms Q36d.PsiW_log_continuousOn
#print axioms Q36d2.Q2_hasDerivAt
#print axioms Q36d2.P2_hasDerivWithinAt_Ici
#print axioms Q36d2.mainPsi_hasDerivAt
#print axioms Q36d2.Gerr_hasDerivWithinAt_Ici
#print axioms Q36d3.Rst_abs_le
#print axioms Q36d3.g_cont
#print axioms Q36d3.intP2_hasDerivAt
#print axioms Q36d3.Gerr_continuousOn
#print axioms Q36d3.Gerr_increment
#print axioms Q36d4.PsiL_eq
#print axioms Q36d4.main_comb
#print axioms Q36d4.rlog_bound
