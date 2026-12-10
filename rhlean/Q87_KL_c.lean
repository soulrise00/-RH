import Mathlib
/-! Q87: step (a) of lem:KL — the coefficients c = (e(θ) − 1)⁻¹. -/

open Complex

/-- x_n = (x_{n+1} − x_n) c_n when x_{n+1} = x_n z, z ≠ 1 -/
theorem KL_c_identity (x z : ℂ) (hz : z ≠ 1) : (x*z - x) * (z - 1)⁻¹ = x := by
  have : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  field_simp

/-- |1 + c| = |c| when |z| = 1 -/
theorem KL_c_norm (z : ℂ) (hz : z ≠ 1) (h1 : ‖z‖ = 1) : ‖1 + (z - 1)⁻¹‖ = ‖(z - 1)⁻¹‖ := by
  have : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have e : 1 + (z - 1)⁻¹ = z * (z - 1)⁻¹ := by field_simp; ring
  rw [e, norm_mul, h1, one_mul]

/-- |e(θ) − 1| = 2|sin πθ| -/
theorem KL_e_sub_one (θ : ℝ) :
    ‖Complex.exp (2*Real.pi*θ*I) - 1‖ = 2*|Real.sin (Real.pi*θ)| := by
  have hexp : Complex.exp (2*Real.pi*θ*I) = ⟨Real.cos (2*Real.pi*θ), Real.sin (2*Real.pi*θ)⟩ := by
    rw [show (2*Real.pi*θ*I : ℂ) = ((2*Real.pi*θ : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re _
    · exact Complex.exp_ofReal_mul_I_im _
  rw [hexp]
  have hsq : ‖(⟨Real.cos (2*Real.pi*θ), Real.sin (2*Real.pi*θ)⟩ : ℂ) - 1‖^2 = (2*|Real.sin (Real.pi*θ)|)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    have h2 : 2*Real.pi*θ = 2*(Real.pi*θ) := by ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul, mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*θ)]
  have := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact this

/-- hence |c| = 1/(2|sin πθ|) -/
theorem KL_c_abs (θ : ℝ) :
    ‖(Complex.exp (2*Real.pi*θ*I) - 1)⁻¹‖ = (2*|Real.sin (Real.pi*θ)|)⁻¹ := by
  rw [norm_inv, KL_e_sub_one]

#print axioms KL_c_identity
#print axioms KL_c_norm
#print axioms KL_c_abs
