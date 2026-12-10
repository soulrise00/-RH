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

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms log_stirling_telescope
#print axioms log_stirlingSeq_le
#print axioms stirling_two_sided
#print axioms Q36.phi_le_zero
#print axioms Q36.phi_ge
#print axioms Q36.phi_bounds
#print axioms Q36.R_bound
