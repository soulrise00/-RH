import Mathlib
open Complex Metric Nat

/-- Q41b (i): iterated derivative of the simple-pole part. -/
theorem pole_iteratedDeriv (n : ℕ) (c ρ s : ℂ) :
    iteratedDeriv n (fun z => c * (z - ρ)⁻¹) s
      = c * ((-1) ^ n * (n ! : ℂ) * (s - ρ) ^ (-1 - n : ℤ)) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv_linear_sub n (1:ℂ) ρ
  simp only [one_mul, one_pow, mul_one] at h
  rw [h]

theorem pole_iteratedDeriv_norm (n : ℕ) (c ρ s : ℂ) :
    ‖iteratedDeriv n (fun z => c * (z - ρ)⁻¹) s‖ / (n ! : ℝ)
      = ‖c‖ / ‖s - ρ‖ ^ (n + 1) := by
  rw [pole_iteratedDeriv]
  have hf : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have he : (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [he, zpow_neg, zpow_natCast]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, Complex.norm_natCast]
  field_simp

/-- Q41b (ii): Cauchy lower bound at a point whose nearest singularity is an isolated simple pole.
If F = c/(z-ρ) + g with g holomorphic on the open disc of radius r3 about s, continuous on its
closure, |g| ≤ M on the circle, and ρ ≠ s, then ‖F^{(n)}(s)‖/n! ≥ ‖c‖ r^{-n-1} - M r3^{-n}, r=|s-ρ|. -/
theorem pole_cauchy_lower (n : ℕ) (c ρ s : ℂ) (g : ℂ → ℂ) (r3 M : ℝ) (hr3 : 0 < r3)
    (hs : s ≠ ρ) (hg : DiffContOnCl ℂ g (ball s r3)) (hM : ∀ z ∈ sphere s r3, ‖g z‖ ≤ M) :
    ‖c‖ / ‖s - ρ‖ ^ (n + 1) - M / r3 ^ n
      ≤ ‖iteratedDeriv n (fun z => c * (z - ρ)⁻¹ + g z) s‖ / (n ! : ℝ) := by
  have hf : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hgc : ContDiffAt ℂ n g s := by
    have h1 : ContDiffOn ℂ n g (ball s r3) :=
      (hg.differentiableOn.contDiffOn isOpen_ball).of_le le_top
    exact h1.contDiffAt (ball_mem_nhds s hr3)
  have hpc : ContDiffAt ℂ n (fun z => c * (z - ρ)⁻¹) s := by
    apply contDiffAt_const.mul
    exact (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hs)
  have hadd : iteratedDeriv n (fun z => c * (z - ρ)⁻¹ + g z) s
      = iteratedDeriv n (fun z => c * (z - ρ)⁻¹) s + iteratedDeriv n g s :=
    iteratedDeriv_add hpc hgc
  have hgb : ‖iteratedDeriv n g s‖ ≤ n ! * M / r3 ^ n :=
    norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr3 hg hM
  have hp := pole_iteratedDeriv_norm n c ρ s
  rw [hadd, ← hp]
  have tri : ∀ A B : ℂ, ‖A‖ - ‖B‖ ≤ ‖A + B‖ := by
    intro A B
    have h := norm_sub_le (A + B) B
    simp only [add_sub_cancel_right] at h
    linarith
  have tri := tri (iteratedDeriv n (fun z => c * (z - ρ)⁻¹) s) (iteratedDeriv n g s)
  have hgb' : ‖iteratedDeriv n g s‖ / (n ! : ℝ) ≤ M / r3 ^ n := by
    rw [div_le_iff₀ hf]; calc _ ≤ n ! * M / r3 ^ n := hgb
      _ = M / r3 ^ n * n ! := by ring
  have := div_le_div_of_nonneg_right tri hf.le
  rw [sub_div] at this
  linarith

/-- Q41b (iii): Cauchy upper bound at the real point α (F holomorphic on the disc). -/
theorem cauchy_upper (n : ℕ) (F : ℂ → ℂ) (a : ℂ) (r3 M : ℝ) (hr3 : 0 < r3)
    (hF : DiffContOnCl ℂ F (ball a r3)) (hM : ∀ z ∈ sphere a r3, ‖F z‖ ≤ M) :
    ‖iteratedDeriv n F a‖ / (n ! : ℝ) ≤ M / r3 ^ n := by
  have hf : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf]
  calc _ ≤ n ! * M / r3 ^ n := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr3 hF hM
    _ = M / r3 ^ n * n ! := by ring

#print axioms pole_cauchy_lower
#print axioms cauchy_upper

