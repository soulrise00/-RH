import Mathlib

section S_Q41dG3b_rescale

/-- Q41d-G3b: rescaling the combined inequality of step23_combined by r^{ν+1}
  into the step-(4) form  ‖c‖ ≤ Σ A_i x_i^ν. -/
theorem rescale_step4 (ν : ℕ) (r r3 r4 a b q C M1 M2 M V c0 : ℝ)
    (hr : 0 < r) (hr3 : 0 < r3) (hr4 : 0 < r4) (ha : 0 < a) (hb : 0 < b)
    (h : c0 / r ^ (ν + 1) - M1 / r3 ^ ν
      ≤ 2*C * (1/a)^((ν:ℝ)+1) + M2 / r4 ^ ν
        + 2 * (M * (2 * b^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1)) + M * (b^ν)⁻¹ * V)) :
    c0 ≤ (M1*r) * (r/r3)^ν + (M2*r) * (r/r4)^ν + (2*C*(r/a)) * (r/a)^ν
        + (4*M*(r*q/b)) * (r*q/b)^ν + (2*M*V*r) * (r/b)^ν := by
  have hn : ((ν:ℝ)+1) = ((ν+1 : ℕ) : ℝ) := by push_cast; ring
  rw [hn, Real.rpow_neg hb.le, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at h
  have hrn : 0 < r ^ (ν+1) := pow_pos hr _
  have h' : c0 ≤ (2*C * (1/a)^(ν+1) + M2 / r4 ^ ν
        + 2 * (M * (2 * (b^(ν+1))⁻¹ * q^(ν+1)) + M * (b^ν)⁻¹ * V) + M1 / r3 ^ ν) * r^(ν+1) := by
    rw [← div_le_iff₀ hrn]; linarith
  refine le_trans h' (le_of_eq ?_)
  simp only [div_pow, mul_pow, pow_succ]
  field_simp
  ring


end S_Q41dG3b_rescale

section S_Q41dG3c_limit
open Filter Topology

/-- Q41d-G3c (i): the exceptional term. If vol(log E_Y) ≤ Y^{-c_E} and ν ≤ κ(α-1) log Y,
  then V (r/b)^ν ≤ (r e^{-c_E/(κ b)} / b)^ν  (b = α - 1). -/
theorem E_term_le (ν : ℕ) (r b κ cE Y V : ℝ) (hr : 0 ≤ r) (hb : 0 < b) (hκ : 0 < κ)
    (hcE : 0 ≤ cE) (hY : 0 < Y) (hV : V ≤ Y ^ (-cE)) (hν : (ν:ℝ) ≤ κ * b * Real.log Y) :
    V * (r/b)^ν ≤ (r * Real.exp (-cE/(κ*b)) / b)^ν := by
  have h1 : Y ^ (-cE) = Real.exp (-cE * Real.log Y) := by
    rw [Real.rpow_def_of_pos hY]; ring_nf
  rw [h1] at hV
  have h2 : Real.exp (-cE * Real.log Y) ≤ Real.exp (-cE/(κ*b)) ^ ν := by
    rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr
    have hkb : 0 < κ * b := mul_pos hκ hb
    have h3 : (ν:ℝ)/(κ*b) ≤ Real.log Y := by rw [div_le_iff₀ hkb]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hcE
    calc -cE * Real.log Y ≤ -(cE * ((ν:ℝ)/(κ*b))) := by linarith
      _ = (ν:ℝ) * (-cE/(κ*b)) := by ring
  have hp : 0 ≤ (r/b)^ν := by positivity
  calc V * (r/b)^ν ≤ Real.exp (-cE/(κ*b)) ^ ν * (r/b)^ν :=
        mul_le_mul_of_nonneg_right (hV.trans h2) hp
    _ = (r * Real.exp (-cE/(κ*b)) / b)^ν := by rw [← mul_pow]; congr 1; ring

/-- Q41d-G3c (ii): if c0 ≤ Σ_i A_i x_i^ν for arbitrarily large ν, with 0 ≤ x_i < 1,
  then c0 ≤ 0. -/
theorem finite_limit {k : ℕ} (c0 : ℝ) (A x : Fin k → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hb : ∀ N : ℕ, ∃ ν ≥ N, c0 ≤ ∑ i, A i * x i ^ ν) : c0 ≤ 0 := by
  by_contra hc
  push_neg at hc
  have ht : Tendsto (fun ν : ℕ => ∑ i, A i * x i ^ ν) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin k))
      (fun i _ => (tendsto_pow_atTop_nhds_zero_of_lt_one (hx0 i) (hx1 i)).const_mul (A i))
    simpa using this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  obtain ⟨ν, hν, hle⟩ := hb N
  linarith [hN ν hν]

/-- Q41d-G3c (iii): the five-term form produced by rescale_step4 + E_term_le. -/
theorem five_term_zero (c0 A1 A2 A3 A4 A5 x1 x2 x3 x4 x5 : ℝ) (hc0 : 0 ≤ c0)
    (h0 : 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ 0 ≤ x4 ∧ 0 ≤ x5)
    (h1 : x1 < 1 ∧ x2 < 1 ∧ x3 < 1 ∧ x4 < 1 ∧ x5 < 1)
    (hb : ∀ N : ℕ, ∃ ν ≥ N,
      c0 ≤ A1 * x1^ν + A2 * x2^ν + A3 * x3^ν + A4 * x4^ν + A5 * x5^ν) : c0 = 0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h0
  obtain ⟨b1, b2, b3, b4, b5⟩ := h1
  have := finite_limit c0 ![A1, A2, A3, A4, A5] ![x1, x2, x3, x4, x5]
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro N; obtain ⟨ν, hν, h⟩ := hb N; exact ⟨ν, hν, by simp [Fin.sum_univ_five]; linarith⟩)
  linarith


end S_Q41dG3c_limit

section S_Q41dG3d2_qY
open Real MeasureTheory Set


/-- x e^{1-x} is monotone on (0,1]. -/
theorem fexp_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x * exp (1 - x) ≤ y * exp (1 - y) := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hlog : 1 - (y/x)⁻¹ ≤ log (y/x) := Real.one_sub_inv_le_log_of_pos (by positivity)
  have hinv : (y/x)⁻¹ = x/y := by field_simp
  have h1 : y - x ≤ 1 - x/y := by
    have : 1 - x/y = (y - x)/y := by field_simp
    rw [this, le_div_iff₀ hy0]; nlinarith
  have h2 : exp (y - x) ≤ y/x := by
    calc exp (y - x) ≤ exp (log (y/x)) := Real.exp_le_exp.mpr (by rw [hinv] at hlog; linarith)
      _ = y/x := Real.exp_log (by positivity)
  have h3 : x * exp (y - x) ≤ y := by rw [le_div_iff₀ hx] at h2; linarith
  have h4 : x * exp (1 - x) = x * exp (y - x) * exp (1 - y) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [h4]; exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- x e^{1-x} is antitone on [1,∞). -/
theorem fexp_anti {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    y * exp (1 - y) ≤ x * exp (1 - x) := by
  have hx0 : 0 < x := by linarith
  have h1 : y/x - 1 ≤ y - x := by
    have : y/x - 1 = (y - x)/x := by field_simp
    rw [this, div_le_iff₀ hx0]; nlinarith
  have h2 : y/x ≤ exp (y - x) := by
    have := Real.add_one_le_exp (y/x - 1)
    have h := Real.exp_le_exp.mpr h1
    linarith
  have h3 : y ≤ x * exp (y - x) := by rw [div_le_iff₀ hx0] at h2; linarith
  have h4 : x * exp (1 - x) = x * exp (y - x) * exp (1 - y) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [h4]; exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- Q41d-4e(ii): parameter choice for thm:Gint step (3).
  κ>1, λ>κ, c,L>0, κcL ≤ m ≤ κcL+1 (e.g. m=⌈κcL⌉), b*=(1+λ/κ)/2 ≤ cL(λ-κ)/2. Then
  cL ≤ m ≤ λcL, and with a=cL/m, b=λcL/m:  a e^{1-a} ≤ (1/κ)e^{1-1/κ},  b e^{1-b} ≤ b* e^{1-b*}. -/
theorem gint_params (c L κ lam m : ℝ) (hc : 0 < c) (hL : 0 < L) (hκ : 1 < κ) (hκl : κ < lam)
    (hm1 : κ*c*L ≤ m) (hm2 : m ≤ κ*c*L + 1)
    (hbig : (1 + lam/κ)/2 ≤ c*L*(lam-κ)/2) :
    c*L ≤ m ∧ m ≤ lam*(c*L) ∧
    (c*L/m) * exp (1 - c*L/m) ≤ (1/κ) * exp (1 - 1/κ) ∧
    (lam*(c*L)/m) * exp (1 - lam*(c*L)/m)
      ≤ ((1 + lam/κ)/2) * exp (1 - (1 + lam/κ)/2) := by
  have hcL : 0 < c*L := mul_pos hc hL
  have hκ0 : 0 < κ := by linarith
  have hbs1 : 1 ≤ (1 + lam/κ)/2 := by
    have : 1 ≤ lam/κ := by rw [le_div_iff₀ hκ0]; linarith
    linarith
  have hm0 : 0 < m := by nlinarith
  have hA : c*L ≤ m := by nlinarith
  have hB : m ≤ lam*(c*L) := by nlinarith
  refine ⟨hA, hB, ?_, ?_⟩
  · apply fexp_mono (by positivity)
    · rw [div_le_div_iff₀ hm0 hκ0]; nlinarith
    · rw [div_le_one hκ0]; linarith
  · apply fexp_anti hbs1
    rw [le_div_iff₀ hm0]
    have e : (1 + lam/κ)/2 * κ = (κ + lam)/2 := by field_simp
    have : (1 + lam/κ)/2 * m ≤ (1 + lam/κ)/2 * (κ*c*L + 1) :=
      mul_le_mul_of_nonneg_left hm2 (by linarith)
    have e2 : (1 + lam/κ)/2 * (κ*c*L + 1) = (κ + lam)/2 * (c*L) + (1 + lam/κ)/2 := by
      rw [mul_add, mul_one, ← e]; ring
    nlinarith




/-- Q41d-G3d (i): the ν ↔ Y bookkeeping of thm:Gint. With L = log Y, b = α-1 and
  ν = ⌈κ b L⌉₊ - 1, all parameter hypotheses of step3_H / E_term_le hold. -/
theorem nu_params (κ lam b L : ℝ) (hκ : 1 < κ) (hκl : κ < lam) (hb : 0 < b) (hL : 0 < L)
    (hbig : (1 + lam/κ)/2 ≤ b*L*(lam-κ)/2) :
    let ν : ℕ := ⌈κ*b*L⌉₊ - 1
    let q : ℝ := max ((1/κ) * exp (1 - 1/κ)) (((1 + lam/κ)/2) * exp (1 - (1 + lam/κ)/2))
    (ν:ℝ) ≤ κ*b*L ∧ κ*b*L - 1 ≤ (ν:ℝ) ∧
    b*L ≤ (ν:ℝ)+1 ∧ (ν:ℝ)+1 ≤ b*(lam*L) ∧
    (b*L/((ν:ℝ)+1)) * exp (1 - b*L/((ν:ℝ)+1)) ≤ q ∧
    (b*(lam*L)/((ν:ℝ)+1)) * exp (1 - b*(lam*L)/((ν:ℝ)+1)) ≤ q := by
  intro ν q
  have hx : 0 < κ*b*L := by have : 0 < κ := by linarith
                            positivity
  have hc1 : 1 ≤ ⌈κ*b*L⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr hx))
  have hνc : (ν:ℝ) + 1 = (⌈κ*b*L⌉₊ : ℝ) := by
    simp only [ν]; rw [Nat.cast_sub hc1]; push_cast; ring
  have hle1 : κ*b*L ≤ (⌈κ*b*L⌉₊ : ℝ) := Nat.le_ceil _
  have hlt1 : (⌈κ*b*L⌉₊ : ℝ) < κ*b*L + 1 := Nat.ceil_lt_add_one hx.le
  obtain ⟨hA, hB, hqa, hqb⟩ := gint_params b L κ lam ((ν:ℝ)+1) hb hL hκ hκl
    (by rw [hνc]; exact hle1) (by rw [hνc]; exact hlt1.le) hbig
  refine ⟨by linarith, by linarith, hA, by linarith, le_trans hqa (le_max_left _ _), ?_⟩
  have e : b*(lam*L) = lam*(b*L) := by ring
  rw [e]; exact le_trans hqb (le_max_right _ _)



/-- x e^{1-x} < 1 for x > 0, x ≠ 1. -/
theorem fexp_lt_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : x * exp (1 - x) < 1 := by
  have h := Real.add_one_lt_exp (show x - 1 ≠ 0 from sub_ne_zero.mpr hx1)
  have he : exp (1 - x) * exp (x - 1) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < exp (1 - x) := exp_pos _
  nlinarith

/-- Q41d-G3d(ii-a): the Chernoff constant q of nu_params satisfies 0 < q < 1. -/
theorem q_lt_one (κ lam : ℝ) (hκ : 1 < κ) (hκl : κ < lam) :
    0 < max ((1/κ) * exp (1 - 1/κ)) (((1 + lam/κ)/2) * exp (1 - (1 + lam/κ)/2)) ∧
    max ((1/κ) * exp (1 - 1/κ)) (((1 + lam/κ)/2) * exp (1 - (1 + lam/κ)/2)) < 1 := by
  have hκ0 : 0 < κ := by linarith
  have h1 : 0 < 1/κ := by positivity
  have h1' : 1/κ ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hκ0.ne'] at h; linarith
  have hl : 1 < lam/κ := by rw [lt_div_iff₀ hκ0]; linarith
  have h2 : 0 < (1 + lam/κ)/2 := by linarith
  have h2' : (1 + lam/κ)/2 ≠ 1 := by intro h; linarith
  refine ⟨lt_max_of_lt_left (by positivity), max_lt (fexp_lt_one h1 h1') (fexp_lt_one h2 h2')⟩

/-- Q41d-G3d(ii-b): for every N and X0 there is Y ≥ X0, Y > 1, satisfying the size condition
  of nu_params and κ b log Y - 1 ≥ N (so ν ≥ N). -/
theorem exists_Y (κ lam b X0 : ℝ) (N : ℕ) (hκ : 1 < κ) (hκl : κ < lam) (hb : 0 < b) :
    ∃ Y : ℝ, X0 ≤ Y ∧ 1 < Y ∧ (1 + lam/κ)/2 ≤ b*(log Y)*(lam-κ)/2 ∧ (N:ℝ) ≤ κ*b*(log Y) - 1 := by
  have hκ0 : 0 < κ := by linarith
  have hkb : 0 < κ*b := mul_pos hκ0 hb
  have hd : 0 < b*(lam-κ) := mul_pos hb (by linarith)
  have hq : 0 < (1 + lam/κ) := by have : 0 < lam/κ := div_pos (by linarith) hκ0
                                  linarith
  set T : ℝ := |X0| + 1 + ((N:ℝ)+1)/(κ*b) + (1 + lam/κ)/(b*(lam-κ)) with hT
  have hN0 : 0 ≤ ((N:ℝ)+1)/(κ*b) := by positivity
  have hQ0 : 0 ≤ (1 + lam/κ)/(b*(lam-κ)) := by positivity
  have hT1 : 1 ≤ T := by have := abs_nonneg X0; linarith
  refine ⟨exp T, ?_, ?_, ?_, ?_⟩
  · have := Real.add_one_le_exp T; have := le_abs_self X0; linarith
  · exact Real.one_lt_exp_iff.mpr (by linarith)
  · rw [Real.log_exp]
    have h3 : (1 + lam/κ)/(b*(lam-κ)) ≤ T := by have := abs_nonneg X0; linarith
    have h4 : (1 + lam/κ) ≤ T * (b*(lam-κ)) := by rwa [div_le_iff₀ hd] at h3
    nlinarith
  · rw [Real.log_exp]
    have h3 : ((N:ℝ)+1)/(κ*b) ≤ T := by have := abs_nonneg X0; linarith
    have h4 : ((N:ℝ)+1) ≤ T * (κ*b) := by rwa [div_le_iff₀ hkb] at h3
    nlinarith


end S_Q41dG3d2_qY

section S_Q41dG1e_Eratio
open Real

/-- Q41d-G1e: the E-part ratio of thm:Gint step (4) is < 1 under the NON-strict
  hypothesis c ≥ κ(1-θ):  0<r<α-θ, θ<1<α, κ>0, c ≥ κ(1-θ) ⇒ r·e^{-c/(κ(α-1))} < α-1. -/
theorem gint_E_ratio_lt {r α θ κ c : ℝ} (hr : 0 < r) (hrα : r < α - θ) (hθ : θ < 1)
    (hα : 1 < α) (hκ : 0 < κ) (hc : κ * (1 - θ) ≤ c) :
    r * exp (-(c / (κ * (α - 1)))) < α - 1 := by
  have ha : 0 < α - 1 := by linarith
  set x := (1 - θ) / (α - 1) with hx
  have hx0 : 0 < x := div_pos (by linarith) ha
  -- e^{-c/(κ(α-1))} ≤ e^{-x}
  have h1 : exp (-(c / (κ * (α - 1)))) ≤ exp (-x) := by
    apply exp_le_exp.mpr
    have : x ≤ c / (κ * (α - 1)) := by
      rw [hx, le_div_iff₀ (mul_pos hκ ha)]
      have : (1 - θ) / (α - 1) * (κ * (α - 1)) = κ * (1 - θ) := by field_simp
      linarith
    linarith
  -- (α-θ) e^{-x} ≤ α-1  ⇔  1+x ≤ e^x
  have h2 : (α - θ) * exp (-x) ≤ α - 1 := by
    have hαθ : α - θ = (α - 1) * (1 + x) := by rw [hx]; field_simp; ring
    rw [hαθ, mul_assoc]
    have : (1 + x) * exp (-x) ≤ 1 := by
      have he := add_one_le_exp x
      have hp : 0 < exp (-x) := exp_pos _
      calc (1 + x) * exp (-x) ≤ exp x * exp (-x) := mul_le_mul_of_nonneg_right (by linarith) hp.le
        _ = 1 := by rw [← exp_add]; simp
    nlinarith
  calc r * exp (-(c / (κ * (α - 1)))) < (α - θ) * exp (-(c / (κ * (α - 1)))) :=
        mul_lt_mul_of_pos_right hrα (exp_pos _)
    _ ≤ (α - θ) * exp (-x) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ α - 1 := h2


end S_Q41dG1e_Eratio
open Real MeasureTheory Set

/-- Q41d-G1: change of variables X = e^u on (1,∞):
  ∫_{(1,∞)} φ(log X) / X dX = ∫_{(0,∞)} φ(u) du  (no integrability hypothesis:
  both sides are Bochner integrals, equal also when not integrable). -/
theorem integral_Ioi_one_log_div (φ : ℝ → ℝ) :
    ∫ X in Ioi (1:ℝ), φ (log X) / X = ∫ u in Ioi (0:ℝ), φ u := by
  have himg : exp '' Ioi (0:ℝ) = Ioi 1 := by
    ext X; constructor
    · rintro ⟨u, hu, rfl⟩; exact one_lt_exp_iff.mpr hu
    · intro hX
      have hX0 : (0:ℝ) < X := lt_trans one_pos hX
      refine ⟨log X, log_pos hX, exp_log hX0⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f := exp) (f' := exp)
    (s := Ioi (0:ℝ)) measurableSet_Ioi
    (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn
    (fun X => φ (log X) / X)
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [smul_eq_mul, log_exp, abs_of_pos (exp_pos u)]
  field_simp

/-- version with the weight X^{-α-1}(log X)^ν written via u: X^{-α} = e^{-α u}. -/
theorem integral_Ioi_one_weight (ψ : ℝ → ℝ) (α : ℝ) :
    ∫ X in Ioi (1:ℝ), ψ (log X) * X ^ (-α - 1) = ∫ u in Ioi (0:ℝ), ψ u * exp (-(α*u)) := by
  have := integral_Ioi_one_log_div (fun u => ψ u * exp (-(α*u)))
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun X hX => ?_)
  have hX0 : (0:ℝ) < X := lt_trans one_pos hX
  rw [rpow_sub hX0, rpow_one, rpow_neg hX0.le, rpow_def_of_pos hX0]
  rw [show -(α * log X) = -(log X * α) by ring, exp_neg]
  ring


/-- Q41d-G1f(a): integrability in u-space. measurable g, |g u| ≤ M e^u on (0,∞), α>1 ⇒
  u ↦ g u · u^ν · e^{-αu} integrable on (0,∞). -/
theorem integrable_dominated_p (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α : ℝ) (hα : 1 < α)
    (hgM : ∀ u, 0 < u → |g u| ≤ M * exp u) :
    IntegrableOn (fun u => g u * u^(ν:ℝ) * exp (-(α*u))) (Ioi 0) := by
  have hc : 0 < α - 1 := by linarith
  have hI0 : IntegrableOn (fun u : ℝ => exp (-((α-1)*u)) * u^(ν:ℝ)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (ν:ℝ)) (b := α-1)
      (by have : (0:ℝ) ≤ ν := Nat.cast_nonneg ν; linarith) (by norm_num) hc
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have hmeas : AEStronglyMeasurable (fun u => g u * u^(ν:ℝ) * exp (-(α*u))) (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    exact (hg.mul (measurable_id.pow_const _)).mul (measurable_exp.comp (measurable_id.const_mul α).neg)
  refine Integrable.mono' (hI0.const_mul M) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun u hu => ?_))
  have hu0 : (0:ℝ) < u := hu
  have hp : 0 ≤ u^(ν:ℝ) * exp (-(α*u)) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ u^(ν:ℝ)),
    abs_of_pos (exp_pos _)]
  calc |g u| * u^(ν:ℝ) * exp (-(α*u)) = |g u| * (u^(ν:ℝ) * exp (-(α*u))) := by ring
    _ ≤ (M * exp u) * (u^(ν:ℝ) * exp (-(α*u))) := mul_le_mul_of_nonneg_right (hgM u hu0) hp
    _ = M * (exp (-((α-1)*u)) * u^(ν:ℝ)) := by
        rw [show -((α-1)*u) = u + -(α*u) by ring, exp_add]; ring

/-- Q41d-G1f(b): the step-(3) identity  -∫_I g w = -∫_{(0,∞)} g w + ∫_{(0,∞)\I} g w. -/
theorem neg_inner_eq_p (f : ℝ → ℝ) (I : Set ℝ) (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0)
    (hf : IntegrableOn f (Ioi 0)) :
    -(∫ u in I, f u) = -(∫ u in Ioi 0, f u) + ∫ u in Ioi 0 \ I, f u := by
  have hU : I ∪ (Ioi 0 \ I) = Ioi (0:ℝ) := union_diff_cancel hI0
  have h := setIntegral_union (μ := volume) (f := f) disjoint_sdiff_right
    (measurableSet_Ioi.diff hI) (hf.mono_set hI0) (hf.mono_set diff_subset)
  rw [hU] at h
  linarith



/-- Q41a (lower tail): Chernoff bound for the Gamma integral. For n>0, 0<a≤1:
∫_{(0,an]} e^{-t} t^{n-1} dt ≤ Γ(n) (a e^{1-a})^n. -/
theorem gamma_lower_tail (n a : ℝ) (hn : 0 < n) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ t in Ioc 0 (a*n), exp (-t) * t^(n-1)
      ≤ Gamma n * (a * exp (1 - a))^n := by
  set r : ℝ := 1 / a with hr
  have hr0 : 0 < r := by positivity
  have hlam : 0 ≤ r - 1 := by rw [hr, sub_nonneg, le_div_iff₀ ha]; linarith
  have hG : IntegrableOn (fun t : ℝ => exp (-t) * t^(n-1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hn
  have hint : IntegrableOn (fun t : ℝ => t^(n-1) * exp (-(r*t))) (Ioi 0) := by
    have h2 : IntegrableOn (fun t : ℝ => exp (-(r*t)) * (r*t)^(n-1)) (Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => exp (-t) * t^(n-1)) 0 hr0).mpr
        (by simpa using hG)
      simpa using this
    have h3 : IntegrableOn (fun t : ℝ => (r^(n-1))⁻¹ * (exp (-(r*t)) * (r*t)^(n-1))) (Ioi 0) :=
      h2.const_mul _
    refine h3.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht
    have hrn : 0 < r^(n-1) := rpow_pos_of_pos hr0 _
    simp only
    rw [mul_rpow hr0.le ht0]; field_simp
  calc ∫ t in Ioc 0 (a*n), exp (-t) * t^(n-1)
      ≤ ∫ t in Ioc 0 (a*n), exp ((r-1)*(a*n)) * (t^(n-1) * exp (-(r*t))) := by
        apply setIntegral_mono_on
        · exact hG.mono_set Ioc_subset_Ioi_self
        · exact (hint.mono_set Ioc_subset_Ioi_self).const_mul _
        · exact measurableSet_Ioc
        · intro t ht
          have ht0 : 0 ≤ t^(n-1) := rpow_nonneg (le_of_lt ht.1) _
          rw [← mul_assoc, mul_comm (exp ((r-1)*(a*n))) (t^(n-1)), mul_assoc, ← exp_add,
            mul_comm (exp (-t))]
          apply mul_le_mul_of_nonneg_left _ ht0
          apply exp_le_exp.mpr
          nlinarith [ht.2, hlam]
    _ ≤ ∫ t in Ioi 0, exp ((r-1)*(a*n)) * (t^(n-1) * exp (-(r*t))) := by
        apply setIntegral_mono_set (hint.const_mul _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
        · exact Filter.Eventually.of_forall (fun t ht => Ioc_subset_Ioi_self ht)
    _ = exp ((r-1)*(a*n)) * ((1/r)^n * Gamma n) := by
        rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hn hr0]
    _ = Gamma n * (a * exp (1 - a))^n := by
        have : (r-1)*(a*n) = (1-a)*n := by rw [hr]; field_simp
        rw [this, hr, one_div_one_div, mul_rpow ha.le (exp_pos _).le, ← Real.exp_mul]
        ring

/-- Q41a (upper tail): for n>0, b≥1: ∫_{[bn,∞)} e^{-t} t^{n-1} dt ≤ Γ(n) (b e^{1-b})^n. -/
theorem gamma_upper_tail (n b : ℝ) (hn : 0 < n) (hb : 1 ≤ b) :
    ∫ t in Ici (b*n), exp (-t) * t^(n-1)
      ≤ Gamma n * (b * exp (1 - b))^n := by
  have hb0 : 0 < b := by linarith
  set r : ℝ := 1 / b with hr
  have hr0 : 0 < r := by positivity
  have hlam : 0 ≤ 1 - r := by
    rw [hr, sub_nonneg, div_le_iff₀ hb0]; linarith
  have hbn : 0 < b*n := mul_pos hb0 hn
  have hG : IntegrableOn (fun t : ℝ => exp (-t) * t^(n-1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hn
  have hsub : Ici (b*n) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hbn ht
  have hint : IntegrableOn (fun t : ℝ => t^(n-1) * exp (-(r*t))) (Ioi 0) := by
    have h2 : IntegrableOn (fun t : ℝ => exp (-(r*t)) * (r*t)^(n-1)) (Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => exp (-t) * t^(n-1)) 0 hr0).mpr
        (by simpa using hG)
      simpa using this
    have h3 : IntegrableOn (fun t : ℝ => (r^(n-1))⁻¹ * (exp (-(r*t)) * (r*t)^(n-1))) (Ioi 0) :=
      h2.const_mul _
    refine h3.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht
    have hrn : 0 < r^(n-1) := rpow_pos_of_pos hr0 _
    simp only
    rw [mul_rpow hr0.le ht0]; field_simp
  calc ∫ t in Ici (b*n), exp (-t) * t^(n-1)
      ≤ ∫ t in Ici (b*n), exp (-((1-r)*(b*n))) * (t^(n-1) * exp (-(r*t))) := by
        apply setIntegral_mono_on
        · exact hG.mono_set hsub
        · exact (hint.mono_set hsub).const_mul _
        · exact measurableSet_Ici
        · intro t ht
          have ht0 : 0 ≤ t^(n-1) := rpow_nonneg (le_of_lt (hsub ht)) _
          rw [← mul_assoc, mul_comm (exp (-((1-r)*(b*n)))) (t^(n-1)), mul_assoc, ← exp_add,
            mul_comm (exp (-t))]
          apply mul_le_mul_of_nonneg_left _ ht0
          apply exp_le_exp.mpr
          have : b*n ≤ t := ht
          nlinarith [this, hlam]
    _ ≤ ∫ t in Ioi 0, exp (-((1-r)*(b*n))) * (t^(n-1) * exp (-(r*t))) := by
        apply setIntegral_mono_set (hint.const_mul _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
        · exact Filter.Eventually.of_forall (fun t ht => hsub ht)
    _ = exp (-((1-r)*(b*n))) * ((1/r)^n * Gamma n) := by
        rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hn hr0]
    _ = Gamma n * (b * exp (1 - b))^n := by
        have : -((1-r)*(b*n)) = (1-b)*n := by rw [hr]; field_simp; ring
        rw [this, hr, one_div_one_div, mul_rpow hb0.le (exp_pos _).le, ← Real.exp_mul]
        ring



/-- Q41d-4c: scaled Gamma upper tail.  For c>0, B>0 with cB ≥ n,
  ∫_{(B,∞)} e^{-cu} u^{n-1} du ≤ c^{-n} Γ(n) (b e^{1-b})^n,  b = cB/n. -/
theorem scaled_upper_tail (n c B : ℝ) (hn : 0 < n) (hc : 0 < c) (hB : 0 < B) (hge : n ≤ c * B) :
    ∫ u in Ioi B, exp (-(c*u)) * u^(n-1)
      ≤ c^(-n) * (Gamma n * ((c*B/n) * exp (1 - c*B/n))^n) := by
  have hb1 : 1 ≤ c*B/n := by rw [le_div_iff₀ hn]; linarith
  have hT := gamma_upper_tail n (c*B/n) hn hb1
  have hbn : c*B/n*n = c*B := by field_simp
  rw [hbn, integral_Ici_eq_integral_Ioi] at hT
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi (fun t => exp (-t) * t^(n-1)) B hc
  have h2 : (∫ u in Ioi B, exp (-(c*u)) * (c*u)^(n-1))
      = c^(n-1) * ∫ u in Ioi B, exp (-(c*u)) * u^(n-1) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt (lt_trans hB hu)
    simp only
    rw [Real.mul_rpow hc.le hu0]; ring
  rw [h2, smul_eq_mul] at h1
  have hcv : (∫ t in Ioi (c*B), exp (-t) * t^(n-1))
      = c^n * ∫ u in Ioi B, exp (-(c*u)) * u^(n-1) := by
    have : c^n = c * c^(n-1) := by
      rw [← Real.rpow_one_add' hc.le (by linarith : (1:ℝ) + (n-1) ≠ 0)]; ring_nf
    rw [this, mul_assoc, h1]; field_simp
  rw [hcv] at hT
  have hcn : 0 < c^n := Real.rpow_pos_of_pos hc n
  rw [Real.rpow_neg hc.le, ← div_eq_inv_mul, le_div_iff₀ hcn, mul_comm]
  exact hT


/-- Q41d-4b: scaled Gamma lower tail.  For c>0, 0<A with cA ≤ n,
  ∫_{(0,A]} e^{-cu} u^{n-1} du ≤ c^{-n} Γ(n) (a e^{1-a})^n,  a = cA/n. -/
theorem scaled_lower_tail (n c A : ℝ) (hn : 0 < n) (hc : 0 < c) (hA : 0 < A) (hle : c * A ≤ n) :
    ∫ u in Ioc 0 A, exp (-(c*u)) * u^(n-1)
      ≤ c^(-n) * (Gamma n * ((c*A/n) * exp (1 - c*A/n))^n) := by
  have ha : 0 < c*A/n := by positivity
  have ha1 : c*A/n ≤ 1 := by rw [div_le_one hn]; exact hle
  have hT := gamma_lower_tail n (c*A/n) hn ha ha1
  have han : c*A/n*n = c*A := by field_simp
  rw [han] at hT
  -- change of variables
  have hcv : (∫ t in (0:ℝ)..(c*A), exp (-t) * t^(n-1))
      = c^n * ∫ u in (0:ℝ)..A, exp (-(c*u)) * u^(n-1) := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := A)
      (fun t => exp (-t) * t^(n-1)) (ne_of_gt hc)
    simp only [mul_zero] at h1
    have h2 : (∫ u in (0:ℝ)..A, exp (-(c*u)) * (c*u)^(n-1))
        = c^(n-1) * ∫ u in (0:ℝ)..A, exp (-(c*u)) * u^(n-1) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hA.le] at hu
      simp only
      rw [Real.mul_rpow hc.le hu.1]; ring
    rw [h2, smul_eq_mul] at h1
    have : c^n = c * c^(n-1) := by
      rw [← Real.rpow_one_add' hc.le (by linarith : (1:ℝ) + (n-1) ≠ 0)]; ring_nf
    rw [this, mul_assoc, h1]; field_simp
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le hA.le] at hcv
  rw [hcv] at hT
  have hcn : 0 < c^n := Real.rpow_pos_of_pos hc n
  rw [Real.rpow_neg hc.le]
  rw [← div_eq_inv_mul, le_div_iff₀ hcn, mul_comm]
  exact hT


/-- Q41d-4d: combined outer-part bound.  For n>0, c>0, 0<A, 0<B, cA ≤ n ≤ cB,
  with a=cA/n, b=cB/n and q ≥ max(a e^{1-a}, b e^{1-b}):
  ∫_{(0,A]} + ∫_{(B,∞)} e^{-cu}u^{n-1} ≤ 2 c^{-n} Γ(n) q^n. -/
theorem outer_part_bound (n c A B q : ℝ) (hn : 0 < n) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hle : c * A ≤ n) (hge : n ≤ c * B)
    (hqa : (c*A/n) * exp (1 - c*A/n) ≤ q) (hqb : (c*B/n) * exp (1 - c*B/n) ≤ q) :
    (∫ u in Ioc 0 A, exp (-(c*u)) * u^(n-1)) + (∫ u in Ioi B, exp (-(c*u)) * u^(n-1))
      ≤ 2 * c^(-n) * Gamma n * q^n := by
  have h1 := scaled_lower_tail n c A hn hc hA hle
  have h2 := scaled_upper_tail n c B hn hc hB hge
  have hpa : 0 ≤ (c*A/n) * exp (1 - c*A/n) := by positivity
  have hpb : 0 ≤ (c*B/n) * exp (1 - c*B/n) := by positivity
  have ea := Real.rpow_le_rpow hpa hqa hn.le
  have eb := Real.rpow_le_rpow hpb hqb hn.le
  have hcn : 0 ≤ c^(-n) := (Real.rpow_pos_of_pos hc _).le
  have hG : 0 ≤ Gamma n := (Real.Gamma_pos_of_pos hn).le
  have k : 0 ≤ c^(-n) * Gamma n := mul_nonneg hcn hG
  have ea' := mul_le_mul_of_nonneg_left ea k
  have eb' := mul_le_mul_of_nonneg_left eb k
  nlinarith [h1, h2, ea', eb']

/-- Integer form: n = ν+1, Γ(ν+1) = ν!. -/
theorem outer_part_bound_nat (ν : ℕ) (c A B q : ℝ) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hle : c * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ c * B)
    (hqa : (c*A/((ν:ℝ)+1)) * exp (1 - c*A/((ν:ℝ)+1)) ≤ q)
    (hqb : (c*B/((ν:ℝ)+1)) * exp (1 - c*B/((ν:ℝ)+1)) ≤ q) :
    ((∫ u in Ioc 0 A, exp (-(c*u)) * u^(ν:ℝ)) + (∫ u in Ioi B, exp (-(c*u)) * u^(ν:ℝ))) / (ν.factorial : ℝ)
      ≤ 2 * c^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1) := by
  have hn : (0:ℝ) < (ν:ℝ)+1 := by positivity
  have h := outer_part_bound ((ν:ℝ)+1) c A B q hn hc hA hB hle hge hqa hqb
  simp only [add_sub_cancel_right] at h
  rw [Real.Gamma_nat_eq_factorial] at h
  have hf : (0:ℝ) < (ν.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ν
  rw [div_le_iff₀ hf]
  linarith




/-- Q41d-G1b: domination on a piece.  If 0 ≤ g ≤ M e^u on (0,∞), α>1, c=α−1, S ⊆ (0,∞) measurable:
  ∫_S g(u) u^ν e^{-αu} ≤ M ∫_S e^{-cu} u^ν. -/
theorem dominated_piece (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α : ℝ) (hα : 1 < α)
    (hg0 : ∀ u, 0 < u → 0 ≤ g u) (hgM : ∀ u, 0 < u → g u ≤ M * exp u)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) :
    ∫ u in S, g u * u^(ν:ℝ) * exp (-(α*u)) ≤ M * ∫ u in S, exp (-((α-1)*u)) * u^(ν:ℝ) := by
  have hc : 0 < α - 1 := by linarith
  have hI0 : IntegrableOn (fun u : ℝ => exp (-((α-1)*u)) * u^(ν:ℝ)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (ν:ℝ)) (b := α-1)
      (by have : (0:ℝ) ≤ ν := Nat.cast_nonneg ν; linarith) (by norm_num) hc
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have hI : IntegrableOn (fun u : ℝ => exp (-((α-1)*u)) * u^(ν:ℝ)) S := hI0.mono_set hS0
  have hpt : ∀ u ∈ S, g u * u^(ν:ℝ) * exp (-(α*u)) ≤ M * (exp (-((α-1)*u)) * u^(ν:ℝ)) := by
    intro u hu
    have hu0 : 0 < u := hS0 hu
    have hp : 0 ≤ u^(ν:ℝ) * exp (-(α*u)) := by positivity
    calc g u * u^(ν:ℝ) * exp (-(α*u)) = g u * (u^(ν:ℝ) * exp (-(α*u))) := by ring
      _ ≤ (M * exp u) * (u^(ν:ℝ) * exp (-(α*u))) := mul_le_mul_of_nonneg_right (hgM u hu0) hp
      _ = M * (exp (u + -(α*u)) * u^(ν:ℝ)) := by rw [exp_add]; ring
      _ = M * (exp (-((α-1)*u)) * u^(ν:ℝ)) := by congr 2; ring_nf
  have hmeas : AEStronglyMeasurable (fun u => g u * u^(ν:ℝ) * exp (-(α*u))) (volume.restrict S) := by
    apply Measurable.aestronglyMeasurable
    exact (hg.mul (measurable_id.pow_const _)).mul (measurable_exp.comp (measurable_id.const_mul α).neg)
  have hL : IntegrableOn (fun u => g u * u^(ν:ℝ) * exp (-(α*u))) S := by
    refine Integrable.mono' (hI.const_mul M) hmeas ?_
    refine (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall (fun u hu => ?_))
    have hu0 : 0 < u := hS0 hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hg0 u hu0; positivity)]
    exact hpt u hu
  rw [← integral_const_mul]
  exact setIntegral_mono_on hL (hI.const_mul M) hS hpt

/-- Q41d-G1b: O-part of thm:Gint step (3) for a function dominated by M e^u. -/
theorem outer_part_dominated (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α A B q : ℝ)
    (hα : 1 < α) (hM : 0 ≤ M) (hg0 : ∀ u, 0 < u → 0 ≤ g u) (hgM : ∀ u, 0 < u → g u ≤ M * exp u)
    (hA : 0 < A) (hB : 0 < B)
    (hle : (α-1) * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ (α-1) * B)
    (hqa : ((α-1)*A/((ν:ℝ)+1)) * exp (1 - (α-1)*A/((ν:ℝ)+1)) ≤ q)
    (hqb : ((α-1)*B/((ν:ℝ)+1)) * exp (1 - (α-1)*B/((ν:ℝ)+1)) ≤ q) :
    ((∫ u in Ioc 0 A, g u * u^(ν:ℝ) * exp (-(α*u))) + (∫ u in Ioi B, g u * u^(ν:ℝ) * exp (-(α*u))))
      / (ν.factorial : ℝ) ≤ M * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1)) := by
  have hc : 0 < α - 1 := by linarith
  have h1 := dominated_piece ν g hg M α hα hg0 hgM (Ioc 0 A) measurableSet_Ioc (fun u hu => hu.1)
  have h2 := dominated_piece ν g hg M α hα hg0 hgM (Ioi B) measurableSet_Ioi
    (fun u hu => lt_trans hB hu)
  have h3 := outer_part_bound_nat ν (α-1) A B q hc hA hB hle hge hqa hqb
  have hf : (0:ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  rw [div_le_iff₀ hf] at h3 ⊢
  calc _ ≤ M * (∫ u in Ioc 0 A, exp (-((α-1)*u)) * u^(ν:ℝ)) + M * (∫ u in Ioi B, exp (-((α-1)*u)) * u^(ν:ℝ)) :=
        add_le_add h1 h2
    _ = M * ((∫ u in Ioc 0 A, exp (-((α-1)*u)) * u^(ν:ℝ)) + (∫ u in Ioi B, exp (-((α-1)*u)) * u^(ν:ℝ))) := by ring
    _ ≤ M * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1) * (ν.factorial:ℝ)) := mul_le_mul_of_nonneg_left h3 hM
    _ = _ := by ring



/-- pointwise: for c>0, u≥0, e^{-cu} u^k / k! ≤ c^{-k}. -/
theorem gamma_density_le (k : ℕ) {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    exp (-(c*u)) * u^k / (k.factorial : ℝ) ≤ (c^k)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp (c*u) (mul_nonneg hc.le hu) k
  have hck : 0 < c^k := pow_pos hc k
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [mul_pow, div_le_iff₀ hf] at h
  rw [div_le_iff₀ hf, ← div_eq_inv_mul, le_div_iff₀ hck, mul_comm _ (c^k)]
  have he : 0 < exp (-(c*u)) := exp_pos _
  have : exp (-(c*u)) * exp (c*u) = 1 := by rw [← exp_add]; simp
  calc c^k * (exp (-(c*u)) * u^k) = exp (-(c*u)) * (c^k * u^k) := by ring
    _ ≤ exp (-(c*u)) * (exp (c*u) * k.factorial) := mul_le_mul_of_nonneg_left h he.le
    _ = k.factorial := by rw [← mul_assoc, this, one_mul]
  

/-- Q41d-4g: exceptional-set part.  E ⊆ [0,∞) measurable, finite volume:
  ∫_E e^{-cu}u^k/k! du ≤ c^{-k} vol(E). -/
theorem exceptional_part (k : ℕ) {c : ℝ} (hc : 0 < c) (E : Set ℝ) (hE : MeasurableSet E)
    (hE0 : E ⊆ Ici 0) (hfin : volume E < ⊤) :
    ∫ u in E, exp (-(c*u)) * u^k / (k.factorial : ℝ) ≤ (c^k)⁻¹ * (volume E).toReal := by
  have hconst : ∫ u in E, (c^k)⁻¹ = (volume E).toReal * (c^k)⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  rw [mul_comm, ← hconst]
  apply setIntegral_mono_on _ (integrableOn_const (by exact hfin.ne)) hE
  · intro u hu; exact gamma_density_le k hc (hE0 hu)
  · -- integrability: bounded measurable function on finite-measure set
    refine Measure.integrableOn_of_bounded (M := (c^k)⁻¹) hfin.ne ?_ ?_
    · fun_prop
    · refine (ae_restrict_iff' hE).mpr (Filter.Eventually.of_forall fun u hu => ?_)
      have hnn : 0 ≤ exp (-(c*u)) * u^k / (k.factorial : ℝ) := by
        have := hE0 hu; simp only [mem_Ici] at this; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact gamma_density_le k hc (hE0 hu)




/-- Q41d-G1c: E-part.  0≤g≤M e^u on (0,∞), α>1, S⊆(0,∞) measurable with finite volume:
  ∫_S g(u) u^ν e^{-αu}/ν! ≤ M (α-1)^{-ν} vol(S). -/
theorem exceptional_dominated (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M α : ℝ) (hα : 1 < α)
    (hM : 0 ≤ M) (hg0 : ∀ u, 0 < u → 0 ≤ g u) (hgM : ∀ u, 0 < u → g u ≤ M * exp u)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (hfin : volume S < ⊤) :
    ∫ u in S, g u * u^(ν:ℝ) * exp (-(α*u)) / (ν.factorial : ℝ)
      ≤ M * ((α-1)^ν)⁻¹ * (volume S).toReal := by
  have hc : 0 < α - 1 := by linarith
  have hf : (0:ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  have hpt : ∀ u ∈ S, g u * u^(ν:ℝ) * exp (-(α*u)) / (ν.factorial : ℝ) ≤ M * ((α-1)^ν)⁻¹ := by
    intro u hu
    have hu0 : 0 < u := hS0 hu
    have hd := gamma_density_le ν hc hu0.le
    rw [Real.rpow_natCast]
    have hp : 0 ≤ u^ν * exp (-(α*u)) / (ν.factorial:ℝ) := by positivity
    calc g u * u^ν * exp (-(α*u)) / (ν.factorial : ℝ) = g u * (u^ν * exp (-(α*u)) / (ν.factorial:ℝ)) := by ring
      _ ≤ (M * exp u) * (u^ν * exp (-(α*u)) / (ν.factorial:ℝ)) := mul_le_mul_of_nonneg_right (hgM u hu0) hp
      _ = M * (exp (-((α-1)*u)) * u^ν / (ν.factorial:ℝ)) := by
          rw [show -((α-1)*u) = u + -(α*u) by ring, exp_add]; ring
      _ ≤ M * ((α-1)^ν)⁻¹ := mul_le_mul_of_nonneg_left hd hM
  have hconst : ∫ u in S, M * ((α-1)^ν)⁻¹ = (volume S).toReal * (M * ((α-1)^ν)⁻¹) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hmeas : AEStronglyMeasurable (fun u => g u * u^(ν:ℝ) * exp (-(α*u)) / (ν.factorial : ℝ))
      (volume.restrict S) := by
    apply Measurable.aestronglyMeasurable
    exact ((hg.mul (measurable_id.pow_const _)).mul
      (measurable_exp.comp (measurable_id.const_mul α).neg)).div_const _
  have hC : IntegrableOn (fun _ : ℝ => M * ((α-1)^ν)⁻¹) S := integrableOn_const (by exact hfin.ne)
  have hL : IntegrableOn (fun u => g u * u^(ν:ℝ) * exp (-(α*u)) / (ν.factorial : ℝ)) S := by
    refine Integrable.mono' hC hmeas ?_
    refine (ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall (fun u hu => ?_))
    have hu0 : 0 < u := hS0 hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hg0 u hu0; positivity)]
    exact hpt u hu
  calc _ ≤ ∫ u in S, M * ((α-1)^ν)⁻¹ := setIntegral_mono_on hL hC hS hpt
    _ = _ := by rw [hconst]; ring


/-- union bound for a function nonnegative on t. -/
lemma setIntegral_union_le_of_nonneg (f : ℝ → ℝ) (s t : Set ℝ) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hf0 : ∀ u ∈ t, 0 ≤ f u)
    (hfs : IntegrableOn f s) (hft : IntegrableOn f t) :
    ∫ u in s ∪ t, f u ≤ (∫ u in s, f u) + ∫ u in t, f u := by
  have h : ∫ u in s ∪ t, f u = (∫ u in s, f u) + (∫ u in t \ s, f u) := by
    rw [← union_diff_self]
    exact setIntegral_union disjoint_sdiff_right (ht.diff hs) hfs (hft.mono_set diff_subset)
  have h2 : ∫ u in t \ s, f u ≤ ∫ u in t, f u :=
    setIntegral_mono_set hft ((ae_restrict_iff' ht).mpr (Filter.Eventually.of_forall hf0))
      (Filter.Eventually.of_forall (fun u (hu : u ∈ t \ s) => hu.1))
  linarith

/-- Q41d-G1i(a): O-part split.  f ≥ 0 integrable on (0,∞), 0 < A, 0 < B, S ⊆ (0,∞) measurable,
  I = Ioc A B \ S:  ∫_{(0,∞)\I} f ≤ ∫_{(0,A]} f + ∫_{(B,∞)} f + ∫_S f. -/
theorem outer_split (f : ℝ → ℝ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (S : Set ℝ) (hS : MeasurableSet S)
    (hS0 : S ⊆ Ioi 0) (hf : IntegrableOn f (Ioi 0)) (hf0 : ∀ u, 0 < u → 0 ≤ f u) :
    ∫ u in Ioi 0 \ (Ioc A B \ S), f u
      ≤ (∫ u in Ioc 0 A, f u) + (∫ u in Ioi B, f u) + ∫ u in S, f u := by
  have hsub : Ioi 0 \ (Ioc A B \ S) ⊆ (Ioc 0 A ∪ Ioi B) ∪ S := by
    intro u ⟨hu0, hu⟩
    by_cases h1 : u ≤ A
    · exact Or.inl (Or.inl ⟨hu0, h1⟩)
    · by_cases h2 : u ≤ B
      · by_contra hc
        exact hu ⟨⟨lt_of_not_ge h1, h2⟩, fun hs => hc (Or.inr hs)⟩
      · exact Or.inl (Or.inr (lt_of_not_ge h2))
  have hP : Ioc 0 A ⊆ Ioi (0:ℝ) := fun u hu => hu.1
  have hQ : Ioi B ⊆ Ioi (0:ℝ) := fun u hu => lt_trans hB hu
  have hPQ : Ioc 0 A ∪ Ioi B ⊆ Ioi (0:ℝ) := union_subset hP hQ
  have hU0 : (Ioc 0 A ∪ Ioi B) ∪ S ⊆ Ioi (0:ℝ) := union_subset hPQ hS0
  have hmeasO : MeasurableSet (Ioi (0:ℝ) \ (Ioc A B \ S)) :=
    measurableSet_Ioi.diff (measurableSet_Ioc.diff hS)
  have hmeasPQ : MeasurableSet (Ioc 0 A ∪ Ioi B) := measurableSet_Ioc.union measurableSet_Ioi
  have h1 : ∫ u in Ioi 0 \ (Ioc A B \ S), f u ≤ ∫ u in (Ioc 0 A ∪ Ioi B) ∪ S, f u :=
    setIntegral_mono_set (hf.mono_set hU0)
      ((ae_restrict_iff' (hmeasPQ.union hS)).mpr (Filter.Eventually.of_forall (fun u hu => hf0 u (hU0 hu))))
      (Filter.Eventually.of_forall hsub)
  have h2 := setIntegral_union_le_of_nonneg f _ S hmeasPQ hS (fun u hu => hf0 u (hS0 hu))
    (hf.mono_set hPQ) (hf.mono_set hS0)
  have h3 := setIntegral_union_le_of_nonneg f (Ioc 0 A) (Ioi B) measurableSet_Ioc measurableSet_Ioi
    (fun u hu => hf0 u (hQ hu)) (hf.mono_set hP) (hf.mono_set hQ)
  linarith

open ArithmeticFunction Finset Real Set Filter Asymptotics Topology MeasureTheory

noncomputable def vk (u : ℝ) : ℝ := max 0 (min (2 * u - 1) (2 - u))
noncomputable def Bfun (x : ℝ) : ℝ := (∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) - 3/4 * x

lemma vk_nonneg (u : ℝ) : 0 ≤ vk u := le_max_left _ _
lemma vk_le_one (u : ℝ) : vk u ≤ 1 := by
  unfold vk; apply max_le (by norm_num)
  rcases le_total u 1 with h | h
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)
lemma vk_zero_of_ge (u : ℝ) (hu : 2 ≤ u) : vk u = 0 := by
  unfold vk; apply le_antisymm _ (le_max_left _ _)
  apply max_le le_rfl; exact le_trans (min_le_right _ _) (by linarith)

/-- Q41d-5a: |Bfun x| ≤ (3(log 4 + 4) + 1) x for x ≥ 1. -/
theorem Bfun_abs_le (x : ℝ) (hx : 1 ≤ x) : |Bfun x| ≤ (3 * (Real.log 4 + 4) + 1) * x := by
  have hx0 : 0 < x := by linarith
  set N : ℕ := ⌊2 * x⌋₊ + 1 with hN
  have hzero : ∀ n ∉ range N, Λ n * vk ((n:ℝ) / x) = 0 := by
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have h2 : 2 * x ≤ n := by
      have := Nat.lt_floor_add_one (2 * x)
      have : (⌊2 * x⌋₊ + 1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [vk_zero_of_ge _ (by rw [le_div_iff₀ hx0]; linarith), mul_zero]
  have htsum : (∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) = ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x) :=
    tsum_eq_sum hzero
  have hS0 : 0 ≤ ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x) :=
    sum_nonneg fun n _ => mul_nonneg vonMangoldt_nonneg (vk_nonneg _)
  have hS1 : ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x) ≤ ∑ n ∈ range N, Λ n :=
    sum_le_sum fun n _ => by
      have := vk_le_one ((n:ℝ) / x); have := (vonMangoldt_nonneg (n := n))
      nlinarith
  have hS2 := Chebyshev.sum_range_vonMangoldt_le N
  have hNx : (N : ℝ) ≤ 3 * x := by
    rw [hN]; push_cast
    have := Nat.floor_le (show (0:ℝ) ≤ 2 * x by linarith)
    linarith
  have hl : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  have hS3 : ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x) ≤ (Real.log 4 + 4) * (3 * x) :=
    le_trans hS1 (le_trans hS2 (mul_le_mul_of_nonneg_left hNx hl))
  unfold Bfun; rw [htsum, abs_le]
  constructor <;> nlinarith

/-- predicate: f decays like t^{-a'} for every a' < a. -/
def DecayBelow (f : ℝ → ℂ) (a : ℝ) : Prop := ∀ a' < a, f =O[atTop] (fun t : ℝ => t ^ (-a'))

lemma decay_log_smul {f : ℝ → ℂ} {a : ℝ} (hf : DecayBelow f a) :
    DecayBelow (fun t => (Real.log t : ℂ) • f t) a := by
  intro a' ha'
  set a'' := (a + a') / 2
  have h1 := hf a'' (by simp only [a'']; linarith)
  have hε : 0 < a'' - a' := by simp only [a'']; linarith
  have h2 : (fun t : ℝ => (Real.log t : ℂ)) =O[atTop] (fun t : ℝ => t ^ (a'' - a')) := by
    have := (isLittleO_log_rpow_atTop hε).isBigO
    refine (IsBigO.of_norm_left ?_ )
    simpa [Complex.norm_real, Real.norm_eq_abs] using this.norm_left
  have h3 := h2.smul h1
  refine h3.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [smul_eq_mul, ← Real.rpow_add ht]
  simp only [one_mul]
  apply le_of_eq; congr 2; ring

lemma ev_zero_log_smul {f : ℝ → ℂ} (h : f =ᶠ[𝓝[>] 0] 0) :
    (fun t => (Real.log t : ℂ) • f t) =ᶠ[𝓝[>] 0] 0 := by
  filter_upwards [h] with t ht; simp [ht]

lemma bigO_of_ev_zero {f : ℝ → ℂ} (h : f =ᶠ[𝓝[>] 0] 0) (b : ℝ) :
    f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) :=
  h.trans_isBigO (isBigO_zero _ _)

/-- one step: derivative of the Mellin transform. -/
lemma mellin_step {f : ℝ → ℂ} {a : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf : DecayBelow f a) (h0 : f =ᶠ[𝓝[>] 0] 0) {w : ℂ} (hw : w.re < a) :
    HasDerivAt (mellin f) (mellin (fun t => (Real.log t : ℂ) • f t) w) w := by
  have h1 : (w.re + a) / 2 < a := by linarith
  have h2 : w.re < (w.re + a) / 2 := by linarith
  have h3 : w.re - 1 < w.re := by linarith
  have := mellin_hasDerivAt_of_isBigO_rpow (s := w) (a := (w.re + a) / 2) (b := w.re - 1) hfc
    (hf _ h1) h2 (bigO_of_ev_zero h0 _) h3
  simpa [Complex.real_smul] using this.2

lemma locInt_log_smul {f : ℝ → ℂ} (hfc : LocallyIntegrableOn f (Ioi 0)) :
    LocallyIntegrableOn (fun t => (Real.log t : ℂ) • f t) (Ioi 0) := by
  apply hfc.continuousOn_smul isOpen_Ioi.isLocallyClosed
  exact (Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono (fun t (ht : (0:ℝ) < t) => ne_of_gt ht)))

lemma locInt_pow {f : ℝ → ℂ} (hfc : LocallyIntegrableOn f (Ioi 0)) (k : ℕ) :
    LocallyIntegrableOn (fun t => (Real.log t : ℂ)^k • f t) (Ioi 0) := by
  induction k with
  | zero => simpa using hfc
  | succ j ihj =>
    have e : (fun t => (Real.log t : ℂ)^(j+1) • f t)
        = (fun t => (Real.log t : ℂ) • ((Real.log t : ℂ)^j • f t)) := by
      ext t; simp [pow_succ, smul_eq_mul]; ring
    rw [e]; exact locInt_log_smul ihj

lemma decay_pow {f : ℝ → ℂ} {a : ℝ} (hf : DecayBelow f a) (k : ℕ) :
    DecayBelow (fun t => (Real.log t : ℂ)^k • f t) a := by
  induction k with
  | zero => simpa using hf
  | succ j ihj =>
    intro a' ha'
    refine (decay_log_smul ihj a' ha').congr_left (fun t => ?_)
    simp [pow_succ, smul_eq_mul]; ring

/-- Q41d-5b: iterated derivative of a Mellin transform, f vanishing near 0, decaying below t^{-a}. -/
theorem mellin_iteratedDeriv {f : ℝ → ℂ} {a : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
    (hf : DecayBelow f a) (h0 : f =ᶠ[𝓝[>] 0] 0) (k : ℕ) :
    ∀ w : ℂ, w.re < a →
      iteratedDeriv k (mellin f) w = mellin (fun t => (Real.log t : ℂ)^k • f t) w := by
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    -- data for the k-th function
    set g : ℝ → ℂ := fun t => (Real.log t : ℂ)^k • f t with hg
    have gc : LocallyIntegrableOn g (Ioi 0) := locInt_pow hfc k
    have gd : DecayBelow g a := decay_pow hf k
    have g0 : g =ᶠ[𝓝[>] 0] 0 := by
      filter_upwards [h0] with t ht; simp [hg, ht]
    have hd := mellin_step gc gd g0 hw
    have hopen : IsOpen {z : ℂ | z.re < a} := isOpen_lt Complex.continuous_re continuous_const
    have heq : iteratedDeriv k (mellin f) =ᶠ[𝓝 w] mellin g :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) (fun z hz => ih z hz)
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]
    congr 1; ext t; simp [hg, pow_succ, smul_eq_mul]; ring



lemma vk_zero_of_nonpos (u : ℝ) (hu : u ≤ 0) : vk u = 0 := by
  unfold vk; apply le_antisymm _ (le_max_left _ _)
  apply max_le le_rfl; exact le_trans (min_le_left _ _) (by linarith)

lemma vk_continuous : Continuous vk := by unfold vk; fun_prop

lemma Bterm_zero (x : ℝ) (n : ℕ) (hn : n ∉ range (⌊2 * |x|⌋₊ + 1)) :
    Λ n * vk ((n:ℝ) / x) = 0 := by
  simp only [Finset.mem_range, not_lt] at hn
  have h2 : 2 * |x| ≤ n := by
    have := Nat.lt_floor_add_one (2 * |x|)
    have : (⌊2 * |x|⌋₊ + 1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rcases lt_or_ge 0 x with hx | hx
  · rw [abs_of_pos hx] at h2
    rw [vk_zero_of_ge _ (by rw [le_div_iff₀ hx]; linarith), mul_zero]
  · rw [vk_zero_of_nonpos _ (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx), mul_zero]

lemma Bfun_measurable : Measurable Bfun := by
  have hsum : Measurable (fun x : ℝ => ∑' n : ℕ, Λ n * vk ((n:ℝ) / x)) := by
    apply measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ range N, Λ n * vk ((n:ℝ) / x))
    · intro N
      apply Finset.measurable_sum
      intro n _
      exact measurable_const.mul (vk_continuous.measurable.comp (measurable_const.div measurable_id))
    · rw [tendsto_pi_nhds]; intro x
      exact (summable_of_ne_finset_zero (Bterm_zero x)).hasSum.tendsto_sum_nat
  unfold Bfun
  exact hsum.sub (measurable_const.mul measurable_id)

/-- the function whose Mellin transform at -s is F(s) = ∫_1^∞ B(X) X^{-s-1} dX. -/
noncomputable def gB : ℝ → ℂ := (Ioi (1:ℝ)).indicator (fun x => (Bfun x : ℂ))

lemma gB_norm_le (x : ℝ) : ‖gB x‖ ≤ ‖((3 * (Real.log 4 + 4) + 1) * x : ℝ)‖ := by
  unfold gB
  by_cases hx : x ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : (1:ℝ) ≤ x := le_of_lt hx
    refine le_trans (Bfun_abs_le x h1) (le_abs_self _)
  · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

lemma gB_locInt : LocallyIntegrableOn gB (Ioi 0) := by
  have hc : LocallyIntegrable (fun x : ℝ => ((3 * (Real.log 4 + 4) + 1) * x : ℝ)) volume :=
    (continuous_const.mul continuous_id).locallyIntegrable
  have hm : AEStronglyMeasurable gB volume := by
    unfold gB
    exact ((Complex.measurable_ofReal.comp Bfun_measurable).indicator measurableSet_Ioi).aestronglyMeasurable
  exact (hc.mono hm (Filter.Eventually.of_forall gB_norm_le)).locallyIntegrableOn _

lemma gB_decay : DecayBelow gB (-1) := by
  intro a' ha'
  refine IsBigO.of_bound (3 * (Real.log 4 + 4) + 1) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hC : 0 ≤ 3 * (Real.log 4 + 4) + 1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  refine le_trans (gB_norm_le t) ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  apply mul_le_mul_of_nonneg_left _ hC
  calc t = t ^ (1:ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ (-a') := Real.rpow_le_rpow_of_exponent_le ht (by linarith)

lemma gB_zero_near0 : gB =ᶠ[𝓝[>] 0] 0 := by
  have : Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [this] with t ht
  unfold gB; rw [indicator_of_notMem (by simp only [Set.mem_Ioi, not_lt]; exact le_of_lt ht)]; rfl

/-- Q41d-5c: for Re w < -1, the k-th derivative of the Mellin transform of 1_{(1,∞)}B is
  the Mellin transform of (log t)^k 1_{(1,∞)}B. -/
theorem gB_mellin_iteratedDeriv (k : ℕ) (w : ℂ) (hw : w.re < -1) :
    iteratedDeriv k (mellin gB) w = mellin (fun t => (Real.log t : ℂ)^k • gB t) w :=
  mellin_iteratedDeriv gB_locInt gB_decay gB_zero_near0 k w hw



lemma gamma_int (ν : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => exp (-(c*u)) * u^(ν:ℝ)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (ν:ℝ)) (b := c)
    (by have : (0:ℝ) ≤ ν := Nat.cast_nonneg ν; linarith) (by norm_num) hc
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]; ring_nf

/-- Q41d-G1g: step (3) of thm:Gint in u-space, abstract form.
  w(u)=u^ν e^{-αu}. If g measurable, |g| ≤ M e^u on (0,∞), g ≤ C e^{θu} on I ⊆ (0,∞), θ < α, 1 < α, then
  ∫_{(0,∞)} |g| w ≤ 2C ∫_{(0,∞)} e^{θu} w − ∫_{(0,∞)} g w + 2 ∫_{(0,∞)\I} |g| w. -/
theorem step3_abstract (ν : ℕ) (g : ℝ → ℝ) (hg : Measurable g) (M C α θ : ℝ)
    (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (hgM : ∀ u, 0 < u → |g u| ≤ M * exp u)
    (I : Set ℝ) (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0)
    (hgI : ∀ u ∈ I, g u ≤ C * exp (θ*u)) :
    ∫ u in Ioi 0, |g u| * (u^(ν:ℝ) * exp (-(α*u)))
      ≤ 2*C * (∫ u in Ioi 0, exp (θ*u) * (u^(ν:ℝ) * exp (-(α*u))))
        - (∫ u in Ioi 0, g u * (u^(ν:ℝ) * exp (-(α*u))))
        + 2 * ∫ u in Ioi 0 \ I, |g u| * (u^(ν:ℝ) * exp (-(α*u))) := by
  set w : ℝ → ℝ := fun u => u^(ν:ℝ) * exp (-(α*u)) with hw
  have hO : MeasurableSet (Ioi (0:ℝ) \ I) := measurableSet_Ioi.diff hI
  -- integrability
  have hgw : IntegrableOn (fun u => g u * w u) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun u => g u * w u) (volume.restrict (Ioi 0)) := by
      apply Measurable.aestronglyMeasurable
      exact hg.mul ((measurable_id.pow_const _).mul (measurable_exp.comp (measurable_id.const_mul α).neg))
    refine Integrable.mono' ((gamma_int ν (by linarith : (0:ℝ) < α - 1)).const_mul M) hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun u hu => ?_))
    have hu0 : (0:ℝ) < u := hu
    have hp : 0 ≤ w u := by simp only [hw]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    calc |g u| * w u ≤ (M * exp u) * w u := mul_le_mul_of_nonneg_right (hgM u hu0) hp
      _ = M * (exp (-((α-1)*u)) * u^(ν:ℝ)) := by
          simp only [hw]; rw [show -((α-1)*u) = u + -(α*u) by ring, exp_add]; ring
  have hagw : IntegrableOn (fun u => |g u| * w u) (Ioi 0) := by
    have hn : IntegrableOn (fun u => ‖g u * w u‖) (Ioi 0) := hgw.norm
    refine IntegrableOn.congr_fun hn (fun u hu => ?_) measurableSet_Ioi
    have hp : 0 ≤ w u := by simp only [hw]; have : (0:ℝ) < u := hu; positivity
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have hew : IntegrableOn (fun u => exp (θ*u) * w u) (Ioi 0) := by
    refine (gamma_int ν (by linarith : (0:ℝ) < α - θ)).congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [hw]; rw [show -((α-θ)*u) = θ*u + -(α*u) by ring, exp_add]; ring
  -- split |g|w and g w over I and O
  have hsplit : ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) →
      ∫ u in Ioi 0, f u = (∫ u in I, f u) + ∫ u in Ioi 0 \ I, f u := by
    intro f hf
    have h := setIntegral_union (μ := volume) (f := f) disjoint_sdiff_right hO
      (hf.mono_set hI0) (hf.mono_set sdiff_subset)
    rwa [union_sdiff_cancel hI0] at h
  have h1 := hsplit _ hagw
  have h2 := hsplit _ hgw
  -- inner: ∫_I |g| w ≤ ∫_I (2C e^{θu} w − g w)
  have hIn : ∫ u in I, |g u| * w u ≤ ∫ u in I, (2*C*(exp (θ*u) * w u) - g u * w u) := by
    refine setIntegral_mono_on (hagw.mono_set hI0)
      (((hew.mono_set hI0).const_mul (2*C)).sub (hgw.mono_set hI0)) hI (fun u hu => ?_)
    have hp : 0 ≤ w u := by simp only [hw]; have : (0:ℝ) < u := hI0 hu; positivity
    have hab : |g u| ≤ 2*C*exp (θ*u) - g u := by
      have := hgI u hu
      rcases abs_cases (g u) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [exp_pos (θ*u), mul_nonneg hC (exp_pos (θ*u)).le]
    nlinarith
  rw [integral_sub ((hew.mono_set hI0).const_mul (2*C)) (hgw.mono_set hI0), integral_const_mul] at hIn
  -- ∫_I e^{θ}w ≤ ∫_{(0,∞)} e^{θ}w (nonneg integrand) needs C ≥ 0; avoid: keep exact split
  have h3 := hsplit _ hew
  -- ∫_O g w ≤ ∫_O |g| w
  have hOg : ∫ u in Ioi 0 \ I, g u * w u ≤ ∫ u in Ioi 0 \ I, |g u| * w u := by
    refine setIntegral_mono_on (hgw.mono_set sdiff_subset) (hagw.mono_set sdiff_subset) hO (fun u hu => ?_)
    have hp : 0 ≤ w u := by simp only [hw]; have : (0:ℝ) < u := hu.1; positivity
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hp
  have hOe : 0 ≤ ∫ u in Ioi 0 \ I, exp (θ*u) * w u := by
    refine setIntegral_nonneg hO (fun u hu => ?_)
    have : (0:ℝ) < u := hu.1; simp only [hw]; positivity
  have hCO := mul_nonneg hC hOe
  have h4 : 2*C*(∫ u in Ioi 0, exp (θ*u) * w u)
      = 2*C*(∫ u in I, exp (θ*u) * w u) + 2*C*(∫ u in Ioi 0 \ I, exp (θ*u) * w u) := by
    rw [h3]; ring
  linarith



/-- Q41d-G1h(a): the I-weight integral. ∫_{(0,∞)} e^{θu} u^ν e^{-αu} du = Γ(ν+1)/(α-θ)^{ν+1}. -/
theorem weight_gamma (ν : ℕ) {α θ : ℝ} (hθα : θ < α) :
    ∫ u in Ioi (0:ℝ), exp (θ*u) * (u^(ν:ℝ) * exp (-(α*u)))
      = (1/(α-θ))^((ν:ℝ)+1) * Real.Gamma ((ν:ℝ)+1) := by
  have hc : 0 < α - θ := by linarith
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (ν:ℝ)+1) (r := α-θ) (by positivity) hc
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [add_sub_cancel_right]
  rw [show -((α-θ)*u) = θ*u + -(α*u) by ring, exp_add]; ring

/-- Q41d-G1h(b): step (3) for the actual B, in u = log X. -/
theorem step3_B (ν : ℕ) (C α θ : ℝ) (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (I : Set ℝ) (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0)
    (hBI : ∀ u ∈ I, Bfun (exp u) ≤ C * exp (θ*u)) :
    ∫ u in Ioi 0, |Bfun (exp u)| * (u^(ν:ℝ) * exp (-(α*u)))
      ≤ 2*C * ((1/(α-θ))^((ν:ℝ)+1) * Real.Gamma ((ν:ℝ)+1))
        - (∫ u in Ioi 0, Bfun (exp u) * (u^(ν:ℝ) * exp (-(α*u))))
        + 2 * ∫ u in Ioi 0 \ I, |Bfun (exp u)| * (u^(ν:ℝ) * exp (-(α*u))) := by
  have hg : Measurable (fun u => Bfun (exp u)) := Bfun_measurable.comp measurable_exp
  have hgM : ∀ u, 0 < u → |Bfun (exp u)| ≤ (3 * (Real.log 4 + 4) + 1) * exp u := fun u hu =>
    Bfun_abs_le (exp u) (by have := add_one_le_exp u; linarith)
  have h := step3_abstract ν (fun u => Bfun (exp u)) hg _ C α θ hα hθα hC hgM I hI hI0 hBI
  rw [weight_gamma ν hθα] at h
  exact h



/-- Q41d-G1i(b): step (3) of thm:Gint for the actual B, all pieces bounded (u = log X).
  M = 17.2 domination; A = log Y, B' = λ log Y, S = log E_Y, I = (A,B'] \ S. -/
theorem step3_B_full (ν : ℕ) (C α θ A B' q : ℝ) (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (hA : 0 < A) (hB : 0 < B')
    (hle : (α-1) * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ (α-1) * B')
    (hqa : ((α-1)*A/((ν:ℝ)+1)) * exp (1 - (α-1)*A/((ν:ℝ)+1)) ≤ q)
    (hqb : ((α-1)*B'/((ν:ℝ)+1)) * exp (1 - (α-1)*B'/((ν:ℝ)+1)) ≤ q)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (hfin : volume S < ⊤)
    (hBI : ∀ u ∈ Ioc A B' \ S, Bfun (exp u) ≤ C * exp (θ*u)) :
    (∫ u in Ioi 0, |Bfun (exp u)| * (u^(ν:ℝ) * exp (-(α*u)))) / (ν.factorial : ℝ)
      ≤ 2*C * (1/(α-θ))^((ν:ℝ)+1)
        - (∫ u in Ioi 0, Bfun (exp u) * (u^(ν:ℝ) * exp (-(α*u)))) / (ν.factorial : ℝ)
        + 2 * ((3 * (Real.log 4 + 4) + 1) * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1))
               + (3 * (Real.log 4 + 4) + 1) * ((α-1)^ν)⁻¹ * (volume S).toReal) := by
  set M : ℝ := 3 * (Real.log 4 + 4) + 1 with hMdef
  have hM : 0 ≤ M := by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); rw [hMdef]; linarith
  set g : ℝ → ℝ := fun u => |Bfun (exp u)| with hgdef
  have hgm : Measurable g := (Bfun_measurable.comp measurable_exp).abs
  have hg0 : ∀ u, 0 < u → 0 ≤ g u := fun u _ => abs_nonneg _
  have hgM : ∀ u, 0 < u → g u ≤ M * exp u := fun u hu =>
    Bfun_abs_le (exp u) (by have := add_one_le_exp u; linarith)
  have hI : MeasurableSet (Ioc A B' \ S) := measurableSet_Ioc.diff hS
  have hI0 : Ioc A B' \ S ⊆ Ioi 0 := fun u hu => lt_trans hA hu.1.1
  have h3 := step3_B ν C α θ hα hθα hC _ hI hI0 hBI
  -- integrability of f = g·w on (0,∞)
  have hfi : IntegrableOn (fun u => g u * (u^(ν:ℝ) * exp (-(α*u)))) (Ioi 0) := by
    have h := integrable_dominated_p ν g hgm M α hα (fun u hu => by rw [abs_of_nonneg (hg0 u hu)]; exact hgM u hu)
    refine h.congr_fun (fun u _ => by ring) measurableSet_Ioi
  have hsp := outer_split (fun u => g u * (u^(ν:ℝ) * exp (-(α*u)))) A B' hA hB S hS hS0 hfi
    (fun u hu => mul_nonneg (hg0 u hu) (by positivity))
  have hout := outer_part_dominated ν g hgm M α A B' q hα hM hg0 hgM hA hB hle hge hqa hqb
  have hexc := exceptional_dominated ν g hgm M α hα hM hg0 hgM S hS hS0 hfin
  have hf : (0:ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  have hGam : Real.Gamma ((ν:ℝ)+1) = ν.factorial := by exact_mod_cast Real.Gamma_nat_eq_factorial ν
  -- reassociate
  have ra : ∀ T : Set ℝ, ∫ u in T, g u * u^(ν:ℝ) * exp (-(α*u)) = ∫ u in T, g u * (u^(ν:ℝ) * exp (-(α*u))) :=
    fun T => by simp_rw [mul_assoc]
  rw [ra, ra] at hout
  rw [integral_div, ra] at hexc
  rw [div_le_iff₀ hf] at hout hexc
  rw [hGam] at h3
  rw [div_le_iff₀ hf]
  have e1 : (2*C*(1/(α-θ))^((ν:ℝ)+1) - (∫ u in Ioi 0, Bfun (exp u) * (u^(ν:ℝ) * exp (-(α*u)))) / (ν.factorial:ℝ)
      + 2*(M*(2*(α-1)^(-((ν:ℝ)+1))*q^((ν:ℝ)+1)) + M*((α-1)^ν)⁻¹*(volume S).toReal)) * (ν.factorial:ℝ)
      = 2*C*((1/(α-θ))^((ν:ℝ)+1) * (ν.factorial:ℝ)) - (∫ u in Ioi 0, Bfun (exp u) * (u^(ν:ℝ) * exp (-(α*u))))
        + 2*(M*(2*(α-1)^(-((ν:ℝ)+1))*q^((ν:ℝ)+1)) * (ν.factorial:ℝ) + M*((α-1)^ν)⁻¹*(volume S).toReal * (ν.factorial:ℝ)) := by
    field_simp
  rw [e1]
  linarith


/-- F(s) = ∫_1^∞ B(X) X^{-s-1} dX, as a function on ℂ. -/
noncomputable def FB (s : ℂ) : ℂ := mellin gB (-s)

/-- (i) FB agrees with the integral of Q3_Mellin_full (mellin_B's left side). -/
theorem FB_eq_integral (s : ℂ) :
    FB s = ∫ x in Ioi (1:ℝ), (Bfun x : ℂ) * (x:ℂ) ^ (-s - 1) := by
  unfold FB mellin gB
  have : (fun t : ℝ => (t:ℂ) ^ (-s - 1) • (Ioi (1:ℝ)).indicator (fun x => (Bfun x : ℂ)) t)
      = (Ioi (1:ℝ)).indicator (fun t => (Bfun t : ℂ) * (t:ℂ) ^ (-s - 1)) := by
    ext t; by_cases ht : t ∈ Ioi (1:ℝ)
    · simp [indicator_of_mem ht, smul_eq_mul, mul_comm]
    · simp [indicator_of_notMem ht]
  rw [this, setIntegral_indicator measurableSet_Ioi]
  have hsub : Ioi (1:ℝ) ⊆ Ioi (0:ℝ) := fun t (ht : (1:ℝ) < t) => (show (0:ℝ) < t by linarith)
  rw [Set.inter_eq_right.mpr hsub]

/-- (ii) normalised derivatives: for Re s > 1,
  (-1)^ν F^{(ν)}(s) = mellin ((log t)^ν gB) (-s). -/
theorem FB_iteratedDeriv (ν : ℕ) (s : ℂ) (hs : 1 < s.re) :
    (-1 : ℂ)^ν * iteratedDeriv ν FB s = mellin (fun t => (Real.log t : ℂ)^ν • gB t) (-s) := by
  have h1 : iteratedDeriv ν FB s = (-1 : ℂ)^ν • iteratedDeriv ν (mellin gB) (-s) := by
    unfold FB; exact iteratedDeriv_comp_neg ν (mellin gB) s
  rw [h1, smul_eq_mul, ← mul_assoc, ← mul_pow]
  norm_num
  exact gB_mellin_iteratedDeriv ν (-s) (by simp; linarith)

/-- (iii) the bound |F_ν(s)| ≤ ∫ |B| w_ν(Re s), in un-normalised form. -/
theorem mellin_log_norm_le (ν : ℕ) (w : ℂ) :
    ‖mellin (fun t => (Real.log t : ℂ)^ν • gB t) w‖
      ≤ ∫ t in Ioi (0:ℝ), t ^ (w.re - 1) * (|Real.log t| ^ ν * ‖gB t‖) := by
  unfold mellin
  refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp



/-- Q41d-G1j(a): for Re s = α > 1,  ‖FB^{(ν)}(s)‖ ≤ ∫_{(0,∞)} |B(e^u)| u^ν e^{-αu} du. -/
theorem FB_deriv_norm_le (ν : ℕ) (s : ℂ) (hs : 1 < s.re) :
    ‖iteratedDeriv ν FB s‖
      ≤ ∫ u in Ioi (0:ℝ), |Bfun (Real.exp u)| * (u^(ν:ℝ) * Real.exp (-(s.re*u))) := by
  have h1 := FB_iteratedDeriv ν s hs
  have hn : ‖iteratedDeriv ν FB s‖ = ‖(-1 : ℂ)^ν * iteratedDeriv ν FB s‖ := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hn, h1]
  refine le_trans (mellin_log_norm_le ν (-s)) (le_of_eq ?_)
  simp only [Complex.neg_re]
  -- integrand vanishes on (0,1]; rewrite as indicator of Ioi 1
  have hind : ∀ t ∈ Ioi (0:ℝ), t ^ (-s.re - 1) * (|Real.log t| ^ ν * ‖gB t‖)
      = (Ioi (1:ℝ)).indicator (fun t => (|Bfun (Real.exp (Real.log t))| * (Real.log t)^(ν:ℝ)) * t ^ (-s.re - 1)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    by_cases h : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h]
      have hl : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt h)
      rw [Real.exp_log ht0, abs_of_nonneg hl, Real.rpow_natCast]
      unfold gB; rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs]; ring
    · rw [indicator_of_notMem h]
      unfold gB; rw [indicator_of_notMem h, norm_zero, mul_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, show max (0:ℝ) 1 = 1 by norm_num]
  have hw := integral_Ioi_one_weight (fun u => |Bfun (Real.exp u)| * u^(ν:ℝ)) s.re
  rw [hw]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring)




/-- Q41d-G1j(b): for real α > 1,
  (-1)^ν FB^{(ν)}(α) = ∫_{(0,∞)} B(e^u) u^ν e^{-αu} du  (as a real number cast to ℂ). -/
theorem FB_deriv_real (ν : ℕ) (α : ℝ) (hα : 1 < α) :
    (-1 : ℂ)^ν * iteratedDeriv ν FB (α:ℂ)
      = (((∫ u in Ioi (0:ℝ), Bfun (Real.exp u) * (u^(ν:ℝ) * Real.exp (-(α*u)))) : ℝ) : ℂ) := by
  rw [FB_iteratedDeriv ν (α:ℂ) (by simpa using hα)]
  unfold mellin
  have hind : ∀ t ∈ Ioi (0:ℝ), (t:ℂ) ^ (-(α:ℂ) - 1) • ((Real.log t : ℂ)^ν • gB t)
      = (((Ioi (1:ℝ)).indicator
          (fun t => (Bfun (Real.exp (Real.log t)) * (Real.log t)^(ν:ℝ)) * t ^ (-α - 1)) t : ℝ) : ℂ) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hc : (t:ℂ) ^ (-(α:ℂ) - 1) = ((t ^ (-α - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht0.le]; push_cast; rfl
    by_cases h : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h]
      unfold gB; rw [indicator_of_mem h, hc, Real.exp_log ht0, Real.rpow_natCast]
      simp only [smul_eq_mul]; push_cast; ring
    · rw [indicator_of_notMem h]; unfold gB; rw [indicator_of_notMem h]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_complex_ofReal]
  congr 1
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, show max (0:ℝ) 1 = 1 by norm_num]
  have hw := integral_Ioi_one_weight (fun u => Bfun (Real.exp u) * u^(ν:ℝ)) α
  rw [hw]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring)




/-- Q41d-G1k: step (3) of thm:Gint for FB itself, on the line Re s = α. -/
theorem step3_FB (ν : ℕ) (C α θ A B' q : ℝ) (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (hA : 0 < A) (hB : 0 < B')
    (hle : (α-1) * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ (α-1) * B')
    (hqa : ((α-1)*A/((ν:ℝ)+1)) * exp (1 - (α-1)*A/((ν:ℝ)+1)) ≤ q)
    (hqb : ((α-1)*B'/((ν:ℝ)+1)) * exp (1 - (α-1)*B'/((ν:ℝ)+1)) ≤ q)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (hfin : volume S < ⊤)
    (hBI : ∀ u ∈ Ioc A B' \ S, Bfun (exp u) ≤ C * exp (θ*u)) (t : ℝ) :
    ‖iteratedDeriv ν FB ((α:ℂ) + (t:ℂ) * Complex.I)‖ / (ν.factorial : ℝ)
      ≤ 2*C * (1/(α-θ))^((ν:ℝ)+1)
        + ‖iteratedDeriv ν FB (α:ℂ)‖ / (ν.factorial : ℝ)
        + 2 * ((3 * (Real.log 4 + 4) + 1) * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1))
               + (3 * (Real.log 4 + 4) + 1) * ((α-1)^ν)⁻¹ * (volume S).toReal) := by
  have hre : ((α:ℂ) + (t:ℂ) * Complex.I).re = α := by simp
  have hs : 1 < ((α:ℂ) + (t:ℂ) * Complex.I).re := by rw [hre]; exact hα
  have h1 := FB_deriv_norm_le ν _ hs
  rw [hre] at h1
  have h2 := FB_deriv_real ν α hα
  set J : ℝ := ∫ u in Ioi (0:ℝ), Bfun (Real.exp u) * (u^(ν:ℝ) * Real.exp (-(α*u))) with hJ
  have hnorm : ‖iteratedDeriv ν FB (α:ℂ)‖ = |J| := by
    have := congrArg norm h2
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at this
    exact this
  have h3 := step3_B_full ν C α θ A B' q hα hθα hC hA hB hle hge hqa hqb S hS hS0 hfin hBI
  have hf : 0 < (ν.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ν
  have h4 := div_le_div_of_nonneg_right h1 hf.le
  have h5 : -J / (ν.factorial : ℝ) ≤ |J| / (ν.factorial : ℝ) :=
    div_le_div_of_nonneg_right (neg_le_abs J) hf.le
  rw [hnorm]
  have h6 : -(J / (ν.factorial : ℝ)) = -J / (ν.factorial : ℝ) := by ring
  linarith



section Q3part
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
  simp only [intervalIntegral.integral_const_mul]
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


end Q3part

/-- the meromorphic right side of Q3's mellin_B. -/
noncomputable def Hfun (s : ℂ) : ℂ := -(deriv riemannZeta s / riemannZeta s) * Vc s - (3/4) / (s - 1)

/-- Q41d-G2a: FB coincides with Hfun on Re s > 1. -/
theorem FB_eq_H (s : ℂ) (hs : 1 < s.re) : FB s = Hfun s := by
  rw [FB_eq_integral]; exact mellin_B s hs

/-- Q41d-G2a: all derivatives of FB agree with those of the meromorphic Hfun on Re s > 1. -/
theorem FB_iteratedDeriv_eq_H (ν : ℕ) (s : ℂ) (hs : 1 < s.re) :
    iteratedDeriv ν FB s = iteratedDeriv ν Hfun s := by
  have hU : {z : ℂ | 1 < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have h : FB =ᶠ[nhds s] Hfun := Filter.mem_of_superset hU (fun z hz => FB_eq_H z hz)
  exact h.iteratedDeriv_eq ν

/-- step (3) restated with Hfun at the real point α. -/
theorem step3_H (ν : ℕ) (C α θ A B' q : ℝ) (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (hA : 0 < A) (hB : 0 < B')
    (hle : (α-1) * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ (α-1) * B')
    (hqa : ((α-1)*A/((ν:ℝ)+1)) * Real.exp (1 - (α-1)*A/((ν:ℝ)+1)) ≤ q)
    (hqb : ((α-1)*B'/((ν:ℝ)+1)) * Real.exp (1 - (α-1)*B'/((ν:ℝ)+1)) ≤ q)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Set.Ioi 0) (hfin : MeasureTheory.volume S < ⊤)
    (hBI : ∀ u ∈ Set.Ioc A B' \ S, Bfun (Real.exp u) ≤ C * Real.exp (θ*u)) (t : ℝ) :
    ‖iteratedDeriv ν Hfun ((α:ℂ) + (t:ℂ) * Complex.I)‖ / (ν.factorial : ℝ)
      ≤ 2*C * (1/(α-θ))^((ν:ℝ)+1)
        + ‖iteratedDeriv ν Hfun (α:ℂ)‖ / (ν.factorial : ℝ)
        + 2 * ((3 * (Real.log 4 + 4) + 1) * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1))
               + (3 * (Real.log 4 + 4) + 1) * ((α-1)^ν)⁻¹ * (MeasureTheory.volume S).toReal) := by
  have h := step3_FB ν C α θ A B' q hα hθα hC hA hB hle hge hqa hqb S hS hS0 hfin hBI t
  rw [FB_iteratedDeriv_eq_H ν _ (by simp; exact hα), FB_iteratedDeriv_eq_H ν _ (by simp; exact hα)] at h
  exact h


open Complex Filter Topology

noncomputable section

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




/-- its continuation across s = 1: the pole of -Vζ'/ζ at 1 cancels against -(3/4)/(s-1). -/
def Hext (s : ℂ) : ℂ := -(Vc s * (deriv riemannZeta₁ s / riemannZeta₁ s)) + dslope Vc 1 s

/-- Q41d-G2b (i): Hfun = Hext wherever s ≠ 1 and ζ₁(s) ≠ 0. -/
theorem Hfun_eq_Hext {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta₁ s ≠ 0) : Hfun s = Hext s := by
  have h := logderiv_split hs1 hz
  unfold Hfun Hext
  linear_combination -h

lemma Z1_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · intro h
    apply riemannZeta_ne_zero_of_one_le_re hs
    rw [riemannZeta_eq_inv_sub_mul h1, h, mul_zero]

/-- Q41d-G2b (ii): Hext is holomorphic on U = {Re s > 0, ζ₁(s) ≠ 0} (in particular at s = 1). -/
theorem Hext_differentiableOn :
    DifferentiableOn ℂ Hext {s : ℂ | 0 < s.re ∧ riemannZeta₁ s ≠ 0} := by
  intro s hs
  have hs0 : 0 < s.re := hs.1
  have hU : {z : ℂ | 0 < z.re} ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0
  have hVd : DifferentiableAt ℂ Vc s := (Vc_differentiableOn s hs0).differentiableAt hU
  have hZa : AnalyticAt ℂ riemannZeta₁ s := differentiable_riemannZeta₁.analyticAt s
  have hZ' : DifferentiableAt ℂ (deriv riemannZeta₁) s := hZa.deriv.differentiableAt
  have hds : DifferentiableAt ℂ (dslope Vc 1) s := by
    have h1 : {z : ℂ | 0 < z.re} ∈ 𝓝 (1:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    have := (Complex.differentiableOn_dslope h1).mpr Vc_differentiableOn
    exact (this s hs0).differentiableAt hU
  apply DifferentiableAt.differentiableWithinAt
  unfold Hext
  exact ((hVd.mul (hZ'.div (differentiable_riemannZeta₁ s) hs.2)).neg).add hds

/-- Q41d-G2b (iii): on Re s > 1 all derivatives of Hfun are those of Hext. -/
theorem Hfun_iteratedDeriv_eq_Hext (ν : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv ν Hfun s = iteratedDeriv ν Hext s := by
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have h : Hfun =ᶠ[𝓝 s] Hext := Filter.mem_of_superset hU (fun z (hz : 1 < z.re) => by
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    exact Hfun_eq_Hext hz1 (Z1_ne_zero_of_one_le_re hz.le))
  exact h.iteratedDeriv_eq ν

/-- Q41d-G2b (iv): Cauchy bound at the real point α for any radius r3 such that the closed
  disc lies in {Re > 0, ζ₁ ≠ 0} (no restriction r3 < α - 1: the pole at 1 is removable). -/
theorem Hfun_alpha_cauchy (ν : ℕ) (α r3 M : ℝ) (hα : 1 < α) (hr3 : 0 < r3)
    (hdisc : Metric.closedBall (α:ℂ) r3 ⊆ {s : ℂ | 0 < s.re ∧ riemannZeta₁ s ≠ 0})
    (hM : ∀ z ∈ Metric.sphere (α:ℂ) r3, ‖Hext z‖ ≤ M) :
    ‖iteratedDeriv ν Hfun (α:ℂ)‖ / (ν.factorial : ℝ) ≤ M / r3 ^ ν := by
  rw [Hfun_iteratedDeriv_eq_Hext ν (by simpa using hα)]
  have hF : DiffContOnCl ℂ Hext (Metric.ball (α:ℂ) r3) :=
    (Hext_differentiableOn.mono hdisc).diffContOnCl_ball le_rfl
  have hf : (0:ℝ) < ν.factorial := by exact_mod_cast Nat.factorial_pos ν
  rw [div_le_iff₀ hf]
  calc _ ≤ ν.factorial * M / r3 ^ ν := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le ν hr3 hF hM
    _ = M / r3 ^ ν * ν.factorial := by ring

end


section Q1part
open Complex

lemma two_cpow_ne_zero (s : ℂ) : (2:ℂ) ^ s ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; norm_num

lemma numer_factor (s : ℂ) :
    (2:ℂ) ^ (s + 1) - 3 + (2:ℂ) ^ (-s)
      = (2 * (2:ℂ) ^ s - 1) * ((2:ℂ) ^ s - 1) / (2:ℂ) ^ s := by
  have h0 := two_cpow_ne_zero s
  rw [Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_one, Complex.cpow_neg]
  field_simp
  ring

lemma norm_two_cpow (s : ℂ) : ‖(2:ℂ) ^ s‖ = (2:ℝ) ^ s.re := by
  have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) s
  simpa using this

theorem Vc_ne_zero {s : ℂ} (hs : 0 < s.re) : Vc s ≠ 0 := by
  have hw : (1:ℝ) < ‖(2:ℂ) ^ s‖ := by
    rw [norm_two_cpow]; exact Real.one_lt_rpow (by norm_num) hs
  have h1 : (2:ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : (2:ℂ) ^ s = 1 := sub_eq_zero.mp h
    rw [this, norm_one] at hw; exact lt_irrefl _ hw
  have h2 : 2 * (2:ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : 2 * (2:ℂ) ^ s = 1 := sub_eq_zero.mp h
    have hn : ‖2 * (2:ℂ) ^ s‖ = 1 := by rw [this, norm_one]
    rw [norm_mul] at hn
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [this] at hn
    linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  unfold Vc
  rw [numer_factor]
  exact div_ne_zero (div_ne_zero (mul_ne_zero h2 h1) (two_cpow_ne_zero s)) (mul_ne_zero hs0 hs1)


end Q1part

section Q41bpart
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



end Q41bpart

section Q41d2part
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



end Q41d2part

section Q41d3part
open Complex Filter Topology Set

/-- Q41d-3 (i): removing a simple pole. If f is holomorphic on U∖{ρ} (U open, ρ ∈ U) and
f = c/(z−ρ) + G on a punctured neighbourhood of ρ with G analytic at ρ, then
g := (z ↦ if z = ρ then G ρ else f z − c/(z−ρ)) is holomorphic on U. -/
theorem remove_simple_pole (f G : ℂ → ℂ) (c ρ : ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f (U \ {ρ})) (hG : AnalyticAt ℂ G ρ)
    (hev : ∀ᶠ z in 𝓝[≠] ρ, f z = c / (z - ρ) + G z) :
    DifferentiableOn ℂ (fun z => if z = ρ then G ρ else f z - c / (z - ρ)) U := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases hzρ : z = ρ
  · subst hzρ
    have heq : (fun w => if w = z then G z else f w - c / (w - z)) =ᶠ[𝓝 z] G := by
      have h1 : ∀ᶠ w in 𝓝[≠] z, (if w = z then G z else f w - c / (w - z)) = G w := by
        filter_upwards [hev, self_mem_nhdsWithin] with w hw hwz
        rw [if_neg (show w ≠ z from hwz), hw]; ring
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with w hw
      by_cases hwz : w = z
      · subst hwz; simp
      · exact hw hwz
    exact (hG.differentiableAt).congr_of_eventuallyEq heq
  · have hopen : IsOpen (U \ {ρ}) := hU.sdiff isClosed_singleton
    have hmem : U \ {ρ} ∈ 𝓝 z := hopen.mem_nhds ⟨hz, hzρ⟩
    have hfd : DifferentiableAt ℂ f z := hf.differentiableAt hmem
    have h2 : DifferentiableAt ℂ (fun w : ℂ => c / (w - ρ)) z :=
      by
        have hne : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
        fun_prop (disch := exact hne)
    have hpd : DifferentiableAt ℂ (fun w => f w - c / (w - ρ)) z := hfd.sub h2
    apply hpd.congr_of_eventuallyEq
    filter_upwards [hmem] with w hw
    rw [if_neg (show w ≠ ρ from hw.2)]

/-- Q41d-3 (ii): dslope of a function holomorphic on an open set U ∋ ρ is holomorphic on U. -/
theorem dslope_differentiableOn (V : ℂ → ℂ) (ρ : ℂ) (U : Set ℂ) (hU : IsOpen U) (hρ : ρ ∈ U)
    (hV : DifferentiableOn ℂ V U) : DifferentiableOn ℂ (dslope V ρ) U :=
  (Complex.differentiableOn_dslope (hU.mem_nhds hρ)).mpr hV



end Q41d3part

section G2c
open Complex Filter Topology Metric

lemma Vc_analyticAt {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Vc z :=
  Vc_differentiableOn.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

lemma dslope_Vc_analyticAt (a : ℂ) (ha : 0 < a.re) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (dslope Vc a) z := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((Complex.differentiableOn_dslope (hU.mem_nhds ha)).mpr Vc_differentiableOn).analyticAt
    (hU.mem_nhds hz)

/-- Q41d-G2c (i): Laurent split of Hext at a zero ρ of ζ₁ (Re ρ > 0) of order m ≥ 1:
  Hext = c_ρ/(z-ρ) + G near ρ, c_ρ = -m·V(ρ) ≠ 0, G analytic at ρ. -/
theorem Hext_principal_part {ρ : ℂ} (hρ : 0 < ρ.re) (h0 : riemannZeta₁ ρ = 0)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, riemannZeta₁ z = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ (-(m:ℂ) * Vc ρ ≠ 0) ∧ ∃ G : ℂ → ℂ, AnalyticAt ℂ G ρ ∧
      ∀ᶠ z in 𝓝[≠] ρ, Hext z = (-(m:ℂ) * Vc ρ) / (z - ρ) + G z := by
  obtain ⟨m, hm, G0, hG0, hev⟩ :=
    order_pos_of_zero riemannZeta₁ ρ (differentiable_riemannZeta₁.analyticAt ρ) h0 hnz
  have hc : -(m:ℂ) * Vc ρ ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_) (Vc_ne_zero hρ)
    exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨m, hm, hc, fun z => -((m:ℂ) * dslope Vc ρ z) - Vc z * G0 z + dslope Vc 1 z, ?_, ?_⟩
  · exact (((analyticAt_const.mul (dslope_Vc_analyticAt ρ hρ hρ)).neg).sub
      ((Vc_analyticAt hρ).mul hG0)).add (dslope_Vc_analyticAt 1 (by simp) hρ)
  · filter_upwards [hev, self_mem_nhdsWithin] with z hz hzρ
    have hzρ' : z ≠ ρ := Set.mem_compl_singleton_iff.mp hzρ
    unfold Hext
    rw [hz, mul_add, mul_principal_part Vc ρ z (m:ℂ) hzρ']
    ring

/-- Q41d-G2c (ii): Cauchy lower bound at s ≠ ρ for Hext with a removable remainder. -/
theorem Hext_lower (n : ℕ) {ρ s c : ℂ} (G : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHU : DifferentiableOn ℂ Hext (U \ {ρ})) (hG : AnalyticAt ℂ G ρ)
    (hev : ∀ᶠ z in 𝓝[≠] ρ, Hext z = c / (z - ρ) + G z) (r3 M : ℝ) (hr3 : 0 < r3)
    (hs : s ≠ ρ) (hball : closedBall s r3 ⊆ U)
    (hM : ∀ z ∈ sphere s r3, ‖(if z = ρ then G ρ else Hext z - c / (z - ρ))‖ ≤ M) :
    ‖c‖ / ‖s - ρ‖ ^ (n + 1) - M / r3 ^ n ≤ ‖iteratedDeriv n Hext s‖ / (n.factorial : ℝ) := by
  set g : ℂ → ℂ := fun z => if z = ρ then G ρ else Hext z - c / (z - ρ) with hgdef
  have hgd : DifferentiableOn ℂ g U := remove_simple_pole Hext G c ρ U hU hHU hG hev
  have hgc : DiffContOnCl ℂ g (ball s r3) := (hgd.mono hball).diffContOnCl_ball le_rfl
  have h := pole_cauchy_lower n c ρ s g r3 M hr3 hs hgc hM
  have heq : (fun z => c * (z - ρ)⁻¹ + g z) =ᶠ[𝓝 s] Hext := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    have hz' : z ≠ ρ := hz
    simp only [hgdef, if_neg hz']
    ring
  rwa [heq.iteratedDeriv_eq n] at h

/-- Q41d-G2c (iii): the same lower bound for Hfun at a point with Re s > 1. -/
theorem Hfun_lower (n : ℕ) {ρ s c : ℂ} (hs1 : 1 < s.re) (G : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHU : DifferentiableOn ℂ Hext (U \ {ρ})) (hG : AnalyticAt ℂ G ρ)
    (hev : ∀ᶠ z in 𝓝[≠] ρ, Hext z = c / (z - ρ) + G z) (r3 M : ℝ) (hr3 : 0 < r3)
    (hs : s ≠ ρ) (hball : closedBall s r3 ⊆ U)
    (hM : ∀ z ∈ sphere s r3, ‖(if z = ρ then G ρ else Hext z - c / (z - ρ))‖ ≤ M) :
    ‖c‖ / ‖s - ρ‖ ^ (n + 1) - M / r3 ^ n ≤ ‖iteratedDeriv n Hfun s‖ / (n.factorial : ℝ) := by
  rw [Hfun_iteratedDeriv_eq_Hext n hs1]
  exact Hext_lower n G U hU hHU hG hev r3 M hr3 hs hball hM

end G2c


section G3a
open Complex Metric

/-- Q41d-G3a: steps (2)+(3) of thm:Gint combined for the actual F = Hfun at s_t = α + it. -/
theorem step23_combined (ν : ℕ) (C α θ A B' q : ℝ) (hα : 1 < α) (hθα : θ < α) (hC : 0 ≤ C)
    (hA : 0 < A) (hB : 0 < B')
    (hle : (α-1) * A ≤ (ν:ℝ)+1) (hge : (ν:ℝ)+1 ≤ (α-1) * B')
    (hqa : ((α-1)*A/((ν:ℝ)+1)) * Real.exp (1 - (α-1)*A/((ν:ℝ)+1)) ≤ q)
    (hqb : ((α-1)*B'/((ν:ℝ)+1)) * Real.exp (1 - (α-1)*B'/((ν:ℝ)+1)) ≤ q)
    (S : Set ℝ) (hS : MeasurableSet S) (hS0 : S ⊆ Set.Ioi 0) (hfin : MeasureTheory.volume S < ⊤)
    (hBI : ∀ u ∈ Set.Ioc A B' \ S, Bfun (Real.exp u) ≤ C * Real.exp (θ*u)) (t : ℝ)
    {ρ c : ℂ} (G : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHU : DifferentiableOn ℂ Hext (U \ {ρ})) (hG : AnalyticAt ℂ G ρ)
    (hev : ∀ᶠ z in nhdsWithin ρ {ρ}ᶜ, Hext z = c / (z - ρ) + G z) (r3 M1 : ℝ) (hr3 : 0 < r3)
    (hs : (α:ℂ) + (t:ℂ) * Complex.I ≠ ρ) (hball : closedBall ((α:ℂ) + (t:ℂ) * Complex.I) r3 ⊆ U)
    (hM1 : ∀ z ∈ sphere ((α:ℂ) + (t:ℂ) * Complex.I) r3,
      ‖(if z = ρ then G ρ else Hext z - c / (z - ρ))‖ ≤ M1)
    (r4 M2 : ℝ) (hr4 : 0 < r4)
    (hdisc : closedBall (α:ℂ) r4 ⊆ {s : ℂ | 0 < s.re ∧ riemannZeta₁ s ≠ 0})
    (hM2 : ∀ z ∈ sphere (α:ℂ) r4, ‖Hext z‖ ≤ M2) :
    ‖c‖ / ‖(α:ℂ) + (t:ℂ) * Complex.I - ρ‖ ^ (ν + 1) - M1 / r3 ^ ν
      ≤ 2*C * (1/(α-θ))^((ν:ℝ)+1) + M2 / r4 ^ ν
        + 2 * ((3 * (Real.log 4 + 4) + 1) * (2 * (α-1)^(-((ν:ℝ)+1)) * q^((ν:ℝ)+1))
               + (3 * (Real.log 4 + 4) + 1) * ((α-1)^ν)⁻¹ * (MeasureTheory.volume S).toReal) := by
  have hre : 1 < ((α:ℂ) + (t:ℂ) * Complex.I).re := by simp; exact hα
  have h1 := Hfun_lower ν hre G U hU hHU hG hev r3 M1 hr3 hs hball hM1
  have h2 := Hfun_alpha_cauchy ν α r4 M2 hα hr4 hdisc hM2
  have h3 := step3_H ν C α θ A B' q hα hθα hC hA hB hle hge hqa hqb S hS hS0 hfin hBI t
  linarith

end G3a



section Gcore
open Complex Metric MeasureTheory Set

/-- Q41d-G3d(iii): the analytic core of thm:Gint, for the actual F (= Hfun/Hext).
  If the G-type hypothesis holds along a sequence Y → ∞, the Laurent coefficient c at the
  nearest zero ρ of s_t = α + it vanishes. -/
theorem gint_core (α θ C κ lam cE : ℝ) (hα : 1 < α) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hκ : 1 < κ) (hκl : κ < lam) (hcE : κ * (1 - θ) ≤ cE)
    (hqα : max ((1/κ) * Real.exp (1 - 1/κ)) (((1 + lam/κ)/2) * Real.exp (1 - (1 + lam/κ)/2))
            * (α - θ) ≤ α - 1)
    (t : ℝ) {ρ c : ℂ} (G : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHU : DifferentiableOn ℂ Hext (U \ {ρ})) (hG : AnalyticAt ℂ G ρ)
    (hev : ∀ᶠ z in nhdsWithin ρ {ρ}ᶜ, Hext z = c / (z - ρ) + G z) (r3 M1 : ℝ) (hr3 : 0 < r3)
    (hs : (α:ℂ) + (t:ℂ) * Complex.I ≠ ρ) (hball : closedBall ((α:ℂ) + (t:ℂ) * Complex.I) r3 ⊆ U)
    (hM1 : ∀ z ∈ sphere ((α:ℂ) + (t:ℂ) * Complex.I) r3,
      ‖(if z = ρ then G ρ else Hext z - c / (z - ρ))‖ ≤ M1)
    (r4 M2 : ℝ) (hr4 : 0 < r4)
    (hdisc : closedBall (α:ℂ) r4 ⊆ {s : ℂ | 0 < s.re ∧ riemannZeta₁ s ≠ 0})
    (hM2 : ∀ z ∈ sphere (α:ℂ) r4, ‖Hext z‖ ≤ M2)
    (hr3' : ‖(α:ℂ) + (t:ℂ) * Complex.I - ρ‖ < r3) (hr4' : ‖(α:ℂ) + (t:ℂ) * Complex.I - ρ‖ < r4)
    (hrθ : ‖(α:ℂ) + (t:ℂ) * Complex.I - ρ‖ < α - θ)
    (hGY : ∀ Y0 : ℝ, ∃ Y ≥ Y0, 1 < Y ∧ ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Ioi 0 ∧
      volume S < ⊤ ∧ (volume S).toReal ≤ Y ^ (-cE) ∧
      ∀ u ∈ Ioc (Real.log Y) (lam * Real.log Y) \ S, Bfun (Real.exp u) ≤ C * Real.exp (θ*u)) :
    c = 0 := by
  set r : ℝ := ‖(α:ℂ) + (t:ℂ) * Complex.I - ρ‖ with hrdef
  set q : ℝ := max ((1/κ) * Real.exp (1 - 1/κ)) (((1 + lam/κ)/2) * Real.exp (1 - (1 + lam/κ)/2))
    with hqdef
  set M : ℝ := 3 * (Real.log 4 + 4) + 1 with hMdef
  have hM : 0 ≤ M := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); rw [hMdef]; linarith
  have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hs)
  have hb : 0 < α - 1 := by linarith
  have ha : 0 < α - θ := by linarith
  have hθα : θ < α := by linarith
  have hκ0 : 0 < κ := by linarith
  have hcE0 : 0 ≤ cE := le_trans (mul_nonneg hκ0.le (by linarith)) hcE
  obtain ⟨hq0, hq1⟩ := q_lt_one κ lam hκ hκl
  have key : ∀ N : ℕ, ∃ ν ≥ N,
      ‖c‖ ≤ (M1*r) * (r/r3)^ν + (M2*r) * (r/r4)^ν + (2*C*(r/(α-θ))) * (r/(α-θ))^ν
        + (4*M*(r*q/(α-1))) * (r*q/(α-1))^ν
        + (2*M*r) * (r * Real.exp (-cE/(κ*(α-1))) / (α-1))^ν := by
    intro N
    obtain ⟨Y0, -, hY01, hbig0, hN0⟩ := exists_Y κ lam (α-1) 0 N hκ hκl hb
    obtain ⟨Y, hYY0, hY1, S, hS, hS0, hfin, hvol, hBI⟩ := hGY Y0
    have hL : Real.log Y0 ≤ Real.log Y := Real.log_le_log (by linarith) hYY0
    have hLpos : 0 < Real.log Y := Real.log_pos hY1
    have hbig : (1 + lam/κ)/2 ≤ (α-1) * Real.log Y * (lam-κ)/2 := by
      have h1 : (α-1) * Real.log Y0 * (lam-κ) ≤ (α-1) * Real.log Y * (lam-κ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hL hb.le
      linarith
    obtain ⟨hν1, hν2, hle, hge, hqa, hqb⟩ := nu_params κ lam (α-1) (Real.log Y) hκ hκl hb hLpos hbig
    refine ⟨⌈κ*(α-1)*Real.log Y⌉₊ - 1, ?_, ?_⟩
    · have h1 : κ*(α-1)*Real.log Y0 ≤ κ*(α-1)*Real.log Y :=
        mul_le_mul_of_nonneg_left hL (mul_pos hκ0 hb).le
      have h2 : (N:ℝ) ≤ ((⌈κ*(α-1)*Real.log Y⌉₊ - 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast h2
    · set ν : ℕ := ⌈κ*(α-1)*Real.log Y⌉₊ - 1 with hνdef
      have h23 := step23_combined ν C α θ (Real.log Y) (lam * Real.log Y) q hα hθα hC hLpos
        (mul_pos (by linarith) hLpos) hle hge hqa hqb S hS hS0 hfin hBI t G U hU hHU hG hev r3 M1 hr3 hs hball
        hM1 r4 M2 hr4 hdisc hM2
      have h5 := rescale_step4 ν r r3 r4 (α-θ) (α-1) q C M1 M2 M (volume S).toReal ‖c‖
        hr0 hr3 hr4 ha hb h23
      have hE := E_term_le ν r (α-1) κ cE Y (volume S).toReal hr0.le hb hκ0 hcE0 (by linarith)
        hvol hν1
      have hE' := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ 2*M*r)
      have e : (2*M*(volume S).toReal*r) * (r/(α-1))^ν
          = (2*M*r) * ((volume S).toReal * (r/(α-1))^ν) := by ring
      linarith
  have hx4 : r*q/(α-1) < 1 := by
    rw [div_lt_one hb]
    calc r*q < (α-θ)*q := mul_lt_mul_of_pos_right hrθ hq0
      _ = q*(α-θ) := by ring
      _ ≤ α-1 := hqα
  have hx5 : r * Real.exp (-cE/(κ*(α-1))) / (α-1) < 1 := by
    rw [div_lt_one hb, neg_div]
    exact gint_E_ratio_lt hr0 hrθ hθ1 hα hκ0 hcE
  have h0 := five_term_zero ‖c‖ _ _ _ _ _ _ _ _ _ _ (norm_nonneg c)
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
    ⟨(div_lt_one hr3).mpr hr3', (div_lt_one hr4).mpr hr4', (div_lt_one ha).mpr hrθ, hx4, hx5⟩ key
  exact norm_eq_zero.mp h0

end Gcore

#print axioms gint_core
