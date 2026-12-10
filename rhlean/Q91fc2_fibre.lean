import Mathlib
/-! Q90a: abstract assembly of lem:KL — (b) + (c) + triangle inequality.
 |S| ≤ |c_0| + |1 + c_M| + ½ |k_M − k_0| when c_n = −½ − (i/2) k_n, k monotone, |x_n| = 1. -/

open Finset

theorem KL_parts' (x c : ℕ → ℂ) : ∀ M : ℕ, (∀ n ≤ M, x n = (x (n+1) - x n) * c n) →
    ∑ n ∈ range (M+2), x n
      = x (M+1) * (1 + c M) - x 0 * c 0 + ∑ n ∈ range M, x (n+1) * (c n - c (n+1)) := by
  intro M
  induction M with
  | zero =>
    intro h
    have h0 := h 0 le_rfl
    simp [Finset.sum_range_succ]
    linear_combination h0
  | succ M ih =>
    intro h
    have hM := ih (fun n hn => h n (by omega))
    have h1 := h (M+1) le_rfl
    rw [Finset.sum_range_succ, hM, Finset.sum_range_succ (fun n => x (n+1) * (c n - c (n+1)))]
    linear_combination h1

theorem tele_monotone' (a : ℕ → ℝ) (N : ℕ) (h : Monotone a ∨ Antitone a) :
    ∑ n ∈ range N, |a (n+1) - a n| = |a N - a 0| := by
  rcases h with h | h
  · have : ∀ n, |a (n+1) - a n| = a (n+1) - a n := fun n =>
      abs_of_nonneg (by linarith [h (Nat.le_succ n)])
    simp_rw [this]
    rw [Finset.sum_range_sub a N, abs_of_nonneg (by linarith [h (Nat.zero_le N)])]
  · have : ∀ n, |a (n+1) - a n| = a n - a (n+1) := fun n => by
      rw [abs_of_nonpos (by linarith [h (Nat.le_succ n)])]; ring
    simp_rw [this]
    rw [Finset.sum_range_sub' a N, abs_of_nonpos (by linarith [h (Nat.zero_le N)])]
    ring

theorem KL_assembly (x c : ℕ → ℂ) (k : ℕ → ℝ) (M : ℕ)
    (hx : ∀ n, ‖x n‖ = 1)
    (hrec : ∀ n ≤ M, x n = (x (n+1) - x n) * c n)
    (hc : ∀ n, c n = -(1/2) - Complex.I/2 * (k n : ℂ))
    (hk : Monotone k ∨ Antitone k) :
    ‖∑ n ∈ range (M+2), x n‖ ≤ ‖c 0‖ + ‖1 + c M‖ + (1/2) * |k M - k 0| := by
  rw [KL_parts' x c M hrec]
  have hd : ∀ n, ‖c n - c (n+1)‖ = (1/2) * |k (n+1) - k n| := by
    intro n
    rw [hc n, hc (n+1)]
    have : (-(1/2) - Complex.I/2 * (k n : ℂ)) - (-(1/2) - Complex.I/2 * (k (n+1) : ℂ))
        = (Complex.I/2) * ((k (n+1) - k n : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hsum : ‖∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖ ≤ (1/2) * |k M - k 0| := by
    calc ‖∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖
        ≤ ∑ n ∈ range M, ‖x (n+1) * (c n - c (n+1))‖ := norm_sum_le _ _
      _ = ∑ n ∈ range M, (1/2) * |k (n+1) - k n| := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, hx, one_mul, hd]
      _ = (1/2) * |k M - k 0| := by rw [← Finset.mul_sum, tele_monotone' k M hk]
  have h1 : ‖x (M+1) * (1 + c M)‖ = ‖1 + c M‖ := by rw [norm_mul, hx, one_mul]
  have h2 : ‖x 0 * c 0‖ = ‖c 0‖ := by rw [norm_mul, hx, one_mul]
  calc ‖x (M+1) * (1 + c M) - x 0 * c 0 + ∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖
      ≤ ‖x (M+1) * (1 + c M) - x 0 * c 0‖ + ‖∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖ := norm_add_le _ _
    _ ≤ ‖x (M+1) * (1 + c M)‖ + ‖x 0 * c 0‖ + ‖∑ n ∈ range M, x (n+1) * (c n - c (n+1))‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖c 0‖ + ‖1 + c M‖ + (1/2) * |k M - k 0| := by rw [h1, h2]; linarith


/-! Q90b: trigonometric combination of lem:KL.
 For α, β ∈ [πλ, π − πλ]:  1/(2 sin α) + 1/(2 sin β) + ½|cot α − cot β| ≤ cot(πλ/2)  (cot written as cos/sin;
 cot(πλ/2) written as tan(π/2 − πλ/2)). No monotonicity of cot is needed: split on the sign of cot α − cot β. -/

open Real

lemma tan_mono_aux {x y : ℝ} (hx : -(π/2) < x) (hy : y < π/2) (hxy : x ≤ y) : tan x ≤ tan y :=
  Real.strictMonoOn_tan.monotoneOn ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy

lemma half_tan (b : ℝ) (hs : sin b ≠ 0) : (1 - cos b) / sin b = tan (b/2) := by
  have hb : b = 2*(b/2) := by ring
  have hc : cos (b/2) ≠ 0 := by
    intro h; apply hs; rw [hb, sin_two_mul, h]; ring
  have hs2 : sin (b/2) ≠ 0 := by
    intro h; apply hs; rw [hb, sin_two_mul, h]; ring
  rw [hb, cos_two_mul, sin_two_mul, tan_eq_sin_div_cos, ← hb]
  field_simp
  nlinarith [sin_sq_add_cos_sq (b/2)]

lemma half_cot (a : ℝ) (hs : sin a ≠ 0) : (1 + cos a) / sin a = tan (π/2 - a/2) := by
  have ha : a = 2*(a/2) := by ring
  have hc : cos (a/2) ≠ 0 := by
    intro h; apply hs; rw [ha, sin_two_mul, h]; ring
  have hs2 : sin (a/2) ≠ 0 := by
    intro h; apply hs; rw [ha, sin_two_mul, h]; ring
  rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, ha, cos_two_mul, sin_two_mul, ← ha]
  field_simp
  ring

theorem KL_trig (l a b : ℝ) (hl : 0 < l)
    (ha : π*l ≤ a) (ha' : a ≤ π - π*l) (hb : π*l ≤ b) (hb' : b ≤ π - π*l) :
    1/(2*sin a) + 1/(2*sin b) + (1/2)*|cos a / sin a - cos b / sin b| ≤ tan (π/2 - π*l/2) := by
  have hpi := Real.pi_pos
  have hpl : 0 < π*l := mul_pos hpi hl
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have T : tan (π/2 - π*l/2) = tan (π/2 - π*l/2) := rfl
  have ca : tan (π/2 - a/2) ≤ tan (π/2 - π*l/2) := tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have cb : tan (π/2 - b/2) ≤ tan (π/2 - π*l/2) := tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have ta : tan (a/2) ≤ tan (π/2 - π*l/2) := tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have tb : tan (b/2) ≤ tan (π/2 - π*l/2) := tan_mono_aux (by nlinarith) (by linarith) (by linarith)
  have e1 := half_cot a hsa.ne'
  have e2 := half_tan b hsb.ne'
  have e3 := half_tan a hsa.ne'
  have e4 := half_cot b hsb.ne'
  rcases le_total 0 (cos a / sin a - cos b / sin b) with h | h
  · rw [abs_of_nonneg h]
    have : 1/(2*sin a) + 1/(2*sin b) + (1/2)*(cos a / sin a - cos b / sin b)
        = (1/2)*((1 + cos a)/sin a + (1 - cos b)/sin b) := by field_simp; ring
    rw [this, e1, e2]; linarith
  · rw [abs_of_nonpos h]
    have : 1/(2*sin a) + 1/(2*sin b) + (1/2)*(-(cos a / sin a - cos b / sin b))
        = (1/2)*((1 - cos a)/sin a + (1 + cos b)/sin b) := by field_simp; ring
    rw [this, e3, e4]; linarith



/-! ### Q90c: instantiation — the full Kusmin–Landau lemma (lem:KL) -/

theorem KL_c_cot_gen (c s k : ℂ) (hk : k*s = c) (hcs : c^2 + s^2 = 1) :
    ((2*c^2 - 1) + (2*s*c) * Complex.I - 1) * (-(1/2) - Complex.I/2 * k) = 1 := by
  linear_combination (-s*c*k)*Complex.I_sq + (c + Complex.I*s)*hk - Complex.I*k*hcs

lemma exp_form (t : ℝ) : Complex.exp (((2*t:ℝ):ℂ) * Complex.I)
    = ((Real.cos (2*t) : ℝ) : ℂ) + ((Real.sin (2*t) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  · rw [Complex.exp_ofReal_mul_I_im]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring

/-- (z − 1)·c = 1 for z = e(φ), c = −½ − (i/2) cot πφ, sin πφ ≠ 0 -/
lemma zc_one (t : ℝ) (hs : Real.sin t ≠ 0) :
    (Complex.exp (((2*t:ℝ):ℂ) * Complex.I) - 1) * (-(1/2) - Complex.I/2 * ((tan (π/2 - t) : ℝ) : ℂ)) = 1 := by
  rw [exp_form, Real.cos_two_mul, Real.sin_two_mul, tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div]
  push_cast
  have hs' : Complex.sin (t:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hs
  have := KL_c_cot_gen (Complex.cos t) (Complex.sin t) (Complex.cos t / Complex.sin t)
    (div_mul_cancel₀ _ hs') (by exact_mod_cast Real.cos_sq_add_sin_sq t)
  linear_combination this

lemma norm_e_sub_one (t : ℝ) :
    ‖Complex.exp (((2*t:ℝ):ℂ) * Complex.I) - 1‖ = 2*|Real.sin t| := by
  rw [exp_form]
  have hsq : ‖((Real.cos (2*t) : ℝ) : ℂ) + ((Real.sin (2*t) : ℝ) : ℂ) * Complex.I - 1‖^2 = (2*|Real.sin t|)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    rw [Real.cos_two_mul, Real.sin_two_mul, mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq t]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem kl_main (f : ℕ → ℝ) (M : ℕ) (m : ℤ) (l : ℝ) (hl : 0 < l)
    (hmono : Monotone (fun n => f (n+1) - f n) ∨ Antitone (fun n => f (n+1) - f n))
    (hrange : ∀ n ≤ M, (m:ℝ) + l ≤ f (n+1) - f n ∧ f (n+1) - f n ≤ m + 1 - l) :
    ‖∑ n ∈ range (M+2), Complex.exp (((2*π*f n : ℝ) : ℂ) * Complex.I)‖ ≤ tan (π/2 - π*l/2) := by
  have hpi := Real.pi_pos
  set φ : ℕ → ℝ := fun n => f (min n M + 1) - f (min n M) - m with hφdef
  have hφ : ∀ n, l ≤ φ n ∧ φ n ≤ 1 - l := by
    intro n
    have := hrange (min n M) (min_le_right _ _)
    simp only [hφdef]; constructor <;> linarith [this.1, this.2]
  have hφM : ∀ n ≤ M, φ n = f (n+1) - f n - m := by
    intro n hn; simp only [hφdef, min_eq_left hn]
  have hsin : ∀ n, 0 < Real.sin (π * φ n) := by
    intro n
    have := hφ n
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  set k : ℕ → ℝ := fun n => tan (π/2 - π * φ n) with hkdef
  set c : ℕ → ℂ := fun n => -(1/2) - Complex.I/2 * (k n : ℂ) with hcdef
  set x : ℕ → ℂ := fun n => Complex.exp (((2*π*f n : ℝ) : ℂ) * Complex.I) with hxdef
  set z : ℕ → ℂ := fun n => Complex.exp (((2*(π * φ n) : ℝ) : ℂ) * Complex.I) with hzdef
  have hzc : ∀ n, (z n - 1) * c n = 1 := fun n => zc_one (π * φ n) (hsin n).ne'
  have hx : ∀ n, ‖x n‖ = 1 := fun n => Complex.norm_exp_ofReal_mul_I _
  have hz1 : ∀ n, ‖z n‖ = 1 := fun n => Complex.norm_exp_ofReal_mul_I _
  have hshift : ∀ n ≤ M, x (n+1) = x n * z n := by
    intro n hn
    simp only [hxdef, hzdef, hφM n hn]
    rw [← Complex.exp_add]
    have hm := Complex.exp_int_mul_two_pi_mul_I m
    rw [show ((2*π*f (n+1) : ℝ) : ℂ) * Complex.I
        = (((2*π*f n : ℝ) : ℂ) * Complex.I + ((2*(π*(f (n+1) - f n - m)) : ℝ) : ℂ) * Complex.I)
          + (m:ℂ) * (2 * π * Complex.I) by push_cast; ring]
    rw [Complex.exp_add, hm, mul_one]
  have hrec : ∀ n ≤ M, x n = (x (n+1) - x n) * c n := by
    intro n hn
    rw [hshift n hn]
    linear_combination (-(x n)) * hzc n
  have hk : Monotone k ∨ Antitone k := by
    have hclamp : Monotone (fun n : ℕ => min n M) := fun a b h => min_le_min_right M h
    have tanmono : ∀ a b : ℕ, φ a ≤ φ b → k b ≤ k a := by
      intro a b h
      have ha := hφ a; have hb := hφ b
      exact tan_mono_aux (by nlinarith) (by nlinarith) (by nlinarith)
    rcases hmono with h | h
    · right
      intro a b hab
      apply tanmono
      have := h (hclamp hab)
      simp only [hφdef]; simp only at this; linarith
    · left
      intro a b hab
      apply tanmono
      have := h (hclamp hab)
      simp only [hφdef]; simp only at this; linarith
  have hc : ∀ n, c n = -(1/2) - Complex.I/2 * (k n : ℂ) := fun n => rfl
  have hA := KL_assembly x c k M hx hrec hc hk
  have hnormc : ∀ n, ‖c n‖ = 1/(2*Real.sin (π * φ n)) := by
    intro n
    have hinv : c n = (z n - 1)⁻¹ := (inv_eq_of_mul_eq_one_right (hzc n)).symm
    rw [hinv, norm_inv, norm_e_sub_one, abs_of_pos (hsin n)]
    ring
  have hnorm1c : ∀ n, ‖1 + c n‖ = ‖c n‖ := by
    intro n
    have : 1 + c n = z n * c n := by linear_combination -(hzc n)
    rw [this, norm_mul, hz1, one_mul]
  have hkcot : ∀ n, k n = Real.cos (π * φ n) / Real.sin (π * φ n) := by
    intro n; simp only [hkdef]; rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div]
  have hT := KL_trig l (π * φ 0) (π * φ M) hl (by nlinarith [hφ 0]) (by nlinarith [hφ 0])
    (by nlinarith [hφ M]) (by nlinarith [hφ M])
  rw [hnorm1c, hnormc, hnormc, hkcot, hkcot, abs_sub_comm] at hA
  have hsum : ∑ n ∈ range (M+2), Complex.exp (((2*π*f n : ℝ) : ℂ) * Complex.I) = ∑ n ∈ range (M+2), x n := rfl
  rw [hsum]
  linarith


/-! Q91b: real-variable Kusmin–Landau (lem:KL, standard form) from kl_main + MVT. -/

theorem theta_eq_deriv (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x) (n : ℕ) :
    ∃ c ∈ Set.Ioo (n:ℝ) ((n:ℝ)+1), F' c = F ((n:ℝ)+1) - F n := by
  have hcont : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope F F' (by linarith : (n:ℝ) < (n:ℝ)+1)
    hcont.continuousOn (fun x _ => hF x)
  have h1 : ((n:ℝ)+1) - n = 1 := by ring
  rw [h1, div_one] at hcd
  exact ⟨c, hc, hcd⟩

theorem theta_mono_of (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x) (hm : Monotone F') :
    Monotone (fun n : ℕ => F ((n:ℝ)+1) - F n) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨c1, hc1, e1⟩ := theta_eq_deriv F F' hF n
  obtain ⟨c2, hc2, e2⟩ := theta_eq_deriv F F' hF (n+1)
  have : c1 ≤ c2 := by push_cast at hc2; linarith [hc1.2, hc2.1]
  have h := hm this
  push_cast at e2 ⊢
  linarith

theorem kl_real (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hm : Monotone F' ∨ Antitone F') (M : ℕ) (m : ℤ) (l : ℝ) (hl : 0 < l)
    (hrange : ∀ x, 0 ≤ x → x ≤ (M:ℝ) + 1 → (m:ℝ) + l ≤ F' x ∧ F' x ≤ m + 1 - l) :
    ‖∑ n ∈ Finset.range (M+2), Complex.exp (((2*π*F n : ℝ) : ℂ) * Complex.I)‖ ≤ tan (π/2 - π*l/2) := by
  have key : (fun n : ℕ => F ((n+1 : ℕ):ℝ) - F n) = (fun n : ℕ => F ((n:ℝ)+1) - F n) := by
    funext n; push_cast; rfl
  apply kl_main (fun n : ℕ => F n) M m l hl
  · show Monotone (fun n : ℕ => F ((n+1 : ℕ):ℝ) - F n) ∨ Antitone (fun n : ℕ => F ((n+1 : ℕ):ℝ) - F n)
    rw [key]
    rcases hm with hm | hm
    · exact Or.inl (theta_mono_of F F' hF hm)
    · right
      have hF' : ∀ x, HasDerivAt (fun y => -F y) (-F' x) x := fun x => (hF x).neg
      have hm' : Monotone (fun x => -F' x) := fun a b h => neg_le_neg (hm h)
      have := theta_mono_of (fun y => -F y) (fun x => -F' x) hF' hm'
      intro a b h
      have := this h
      simp only at this
      linarith
  · intro n hn
    show (m:ℝ) + l ≤ F ((n+1 : ℕ):ℝ) - F n ∧ F ((n+1 : ℕ):ℝ) - F n ≤ m + 1 - l
    obtain ⟨c, hc, e⟩ := theta_eq_deriv F F' hF n
    have hnM : (n:ℝ) ≤ M := by exact_mod_cast hn
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have := hrange c (by linarith [hc.1]) (by linarith [hc.2])
    push_cast
    rw [← e]
    exact this



/-! Q91f-a: shifted Kusmin–Landau, sum over n ∈ [N, N+M+1] with F' range on [N, N+M+1]. -/
theorem kl_real_shift (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hm : Monotone F' ∨ Antitone F') (N M : ℕ) (m : ℤ) (l : ℝ) (hl : 0 < l)
    (hrange : ∀ x, (N:ℝ) ≤ x → x ≤ (N:ℝ) + M + 1 → (m:ℝ) + l ≤ F' x ∧ F' x ≤ m + 1 - l) :
    ‖∑ n ∈ Finset.Ico N (N + (M+2)), Complex.exp (((2*π*F n : ℝ) : ℂ) * Complex.I)‖
      ≤ tan (π/2 - π*l/2) := by
  have hG : ∀ x, HasDerivAt (fun y => F (y + N)) (F' (x + N)) x := by
    intro x
    exact (hF (x + N)).comp_add_const x (N:ℝ)
  have hmG : Monotone (fun x => F' (x + N)) ∨ Antitone (fun x => F' (x + N)) := by
    rcases hm with h | h
    · exact Or.inl (fun a b hab => h (by linarith))
    · exact Or.inr (fun a b hab => h (by linarith))
  have key := kl_real (fun y => F (y + N)) (fun x => F' (x + N)) hG hmG M m l hl
    (fun x h0 h1 => hrange (x + N) (by linarith) (by linarith))
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  convert key using 4 with n _
  push_cast; ring_nf




/-! Q91f-c1: a label class {n ∈ [A,B] : F'(n) ∈ [m+δ, m+1−δ]} (F' monotone) is an integer interval,
 so its exponential sum is ≤ cot(πδ/2). -/
theorem tan_ge_one (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 1/2) : 1 ≤ tan (π/2 - π*l/2) := by
  have h1 : π/4 ≤ π/2 - π*l/2 := by nlinarith [Real.pi_pos]
  have h2 : π/2 - π*l/2 < π/2 := by nlinarith [Real.pi_pos]
  rw [← Real.tan_pi_div_four]
  have hp := Real.pi_pos
  exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ h1

theorem label_class_bound (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hm : Monotone F') (A B : ℕ) (m : ℤ) (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 1/2) :
    ‖∑ n ∈ (Finset.Icc A B).filter (fun n : ℕ => (m:ℝ) + l ≤ F' n ∧ F' n ≤ m + 1 - l),
        Complex.exp (((2*π*F n : ℝ) : ℂ) * Complex.I)‖ ≤ tan (π/2 - π*l/2) := by
  set S := (Finset.Icc A B).filter (fun n : ℕ => (m:ℝ) + l ≤ F' n ∧ F' n ≤ m + 1 - l) with hS
  have ht1 := tan_ge_one l hl hl2
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp; linarith
  set N := S.min' h
  set K := S.max' h
  have hN : N ∈ S := S.min'_mem h
  have hK : K ∈ S := S.max'_mem h
  rw [hS, Finset.mem_filter] at hN hK
  have hNK : N ≤ K := S.min'_le_max' h
  have hEq : S = Finset.Icc N K := by
    ext n
    constructor
    · intro hn; exact Finset.mem_Icc.2 ⟨S.min'_le n hn, S.le_max' n hn⟩
    · intro hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
      rw [hS, Finset.mem_filter]
      have hA := (Finset.mem_Icc.1 hN.1).1
      have hB := (Finset.mem_Icc.1 hK.1).2
      refine ⟨Finset.mem_Icc.2 ⟨le_trans hA h1, le_trans h2 hB⟩, ?_, ?_⟩
      · exact le_trans hN.2.1 (hm (by exact_mod_cast h1))
      · exact le_trans (hm (by exact_mod_cast h2)) hK.2.2
  rw [hEq]
  rcases Nat.eq_or_lt_of_le hNK with h0 | h0
  · rw [← h0, Finset.Icc_self, Finset.sum_singleton]
    rw [Complex.norm_exp_ofReal_mul_I]; exact ht1
  · obtain ⟨M, hM⟩ : ∃ M, K = N + M + 1 := ⟨K - N - 1, by omega⟩
    have hI : Finset.Icc N K = Finset.Ico N (N + (M+2)) := by
      ext n; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI]
    apply kl_real_shift F F' hF (Or.inl hm) N M m l hl
    intro x hx1 hx2
    have hKx : x ≤ (K:ℝ) := by rw [hM]; push_cast; linarith
    exact ⟨le_trans hN.2.1 (hm hx1), le_trans (hm hKx) hK.2.2⟩




/-! Q91f-c2: fibre decomposition. With good(n) := ∃ m, F'(n) ∈ [m+δ, m+1−δ] and Λ = ⌊F'⌋(good),
 ‖Σ_{[A,B]} e(F n)‖ ≤ #bad + #Λ · cot(πδ/2). -/
theorem band_floor (y : ℝ) (m : ℤ) (l : ℝ) (hl : 0 < l) (h : (m:ℝ) + l ≤ y ∧ y ≤ m + 1 - l) :
    ⌊y⌋ = m := by
  rw [Int.floor_eq_iff]; constructor <;> linarith [h.1, h.2]

open Classical in
theorem fibre_decomp (F F' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hm : Monotone F') (A B : ℕ) (l : ℝ) (hl : 0 < l) (hl2 : l ≤ 1/2) :
    ‖∑ n ∈ Finset.Icc A B, Complex.exp (((2*π*F n : ℝ) : ℂ) * Complex.I)‖ ≤
      (((Finset.Icc A B).filter (fun n : ℕ => ¬ ∃ m : ℤ, (m:ℝ) + l ≤ F' n ∧ F' n ≤ m + 1 - l)).card : ℝ)
      + ((((Finset.Icc A B).filter (fun n : ℕ => ∃ m : ℤ, (m:ℝ) + l ≤ F' n ∧ F' n ≤ m + 1 - l)).image
            (fun n : ℕ => ⌊F' n⌋)).card : ℝ) * tan (π/2 - π*l/2) := by
  set T := Finset.Icc A B
  set good := fun n : ℕ => ∃ m : ℤ, (m:ℝ) + l ≤ F' n ∧ F' n ≤ m + 1 - l
  set x := fun n : ℕ => Complex.exp (((2*π*F n : ℝ) : ℂ) * Complex.I)
  set Gd := T.filter good
  set Λ := Gd.image (fun n : ℕ => ⌊F' n⌋)
  rw [← Finset.sum_filter_add_sum_filter_not T good]
  have hbad : ‖∑ n ∈ T.filter (fun n => ¬ good n), x n‖ ≤ ((T.filter (fun n => ¬ good n)).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul (T.filter (fun n => ¬ good n)) (fun n => ‖x n‖) 1
      (fun n _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    simpa using this
  have hgood : ‖∑ n ∈ Gd, x n‖ ≤ (Λ.card : ℝ) * tan (π/2 - π*l/2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Gd) (t := Λ) (g := fun n : ℕ => ⌊F' n⌋)
          (fun n hn => Finset.mem_image_of_mem _ hn)]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro m _
    have hfib : Gd.filter (fun n : ℕ => ⌊F' n⌋ = m) =
        T.filter (fun n : ℕ => (m:ℝ) + l ≤ F' n ∧ F' n ≤ m + 1 - l) := by
      ext n
      simp only [Gd, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hT, k, hk⟩, hf⟩
        have := band_floor _ k l hl hk
        refine ⟨hT, ?_⟩
        rw [← hf, this]; exact hk
      · rintro ⟨hT, hk⟩
        exact ⟨⟨hT, m, hk⟩, band_floor _ m l hl hk⟩
    rw [hfib]
    exact label_class_bound F F' hF hm A B m l hl hl2
  calc ‖∑ n ∈ Gd, x n + ∑ n ∈ T.filter (fun n => ¬ good n), x n‖
      ≤ ‖∑ n ∈ Gd, x n‖ + ‖∑ n ∈ T.filter (fun n => ¬ good n), x n‖ := norm_add_le _ _
    _ ≤ _ := by linarith

#print axioms fibre_decomp

