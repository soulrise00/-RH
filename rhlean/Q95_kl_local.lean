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


theorem slope_lower (F G : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (G x) x) (lam : ℝ)
    (hG : ∀ x, lam ≤ G x) (x y : ℝ) (hxy : x < y) : lam * (y - x) ≤ F y - F x := by
  have hcont : Continuous F := continuous_iff_continuousAt.2 (fun z => (hF z).continuousAt)
  obtain ⟨c, _, hcd⟩ := exists_hasDerivAt_eq_slope F G hxy hcont.continuousOn (fun z _ => hF z)
  have hpos : 0 < y - x := by linarith
  have : F y - F x = G c * (y - x) := by rw [hcd]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (hG c) hpos.le

theorem Im_diam (F G : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (G x) x) (lam δ m : ℝ) (hlam : 0 < lam)
    (hG : ∀ x, lam ≤ G x) (x y : ℝ) (hx : |F x - m| < δ) (hy : |F y - m| < δ) :
    |y - x| ≤ 2 * δ / lam := by
  rw [le_div_iff₀ hlam]
  rcases lt_trichotomy x y with h | h | h
  · have := slope_lower F G hF lam hG x y h
    rw [abs_of_pos (by linarith)]
    have a1 := (abs_lt.1 hx); have a2 := (abs_lt.1 hy)
    nlinarith
  · subst h; simp; have := abs_nonneg (F x - m); linarith
  · have := slope_lower F G hF lam hG y x h
    rw [abs_of_neg (by linarith)]
    have a1 := (abs_lt.1 hx); have a2 := (abs_lt.1 hy)
    nlinarith



/-! Q91f-c3a: counting the bands Λ and the bad points. -/
theorem int_card_of_diam (S : Finset ℤ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ((b:ℝ) - a) ≤ D) : (S.card : ℝ) ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h; simp; linarith
  set a0 := S.min' h
  have hsub : S ⊆ Finset.Icc a0 (a0 + ⌊D⌋) := by
    intro b hb
    rw [Finset.mem_Icc]
    refine ⟨S.min'_le b hb, ?_⟩
    have h1 := hS a0 (S.min'_mem h) b hb
    have h2 : b - a0 ≤ ⌊D⌋ := by
      apply Int.le_floor.2; push_cast; linarith
    linarith
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have hf : 0 ≤ ⌊D⌋ := Int.floor_nonneg.2 hD
  have : (a0 + ⌊D⌋ + 1 - a0).toNat = (⌊D⌋ + 1).toNat := by ring_nf
  rw [this] at hc
  have h3 : ((⌊D⌋ + 1).toNat : ℤ) = ⌊D⌋ + 1 := Int.toNat_of_nonneg (by linarith)
  have h4 : (S.card : ℤ) ≤ ⌊D⌋ + 1 := by rw [← h3]; exact_mod_cast hc
  have h5 : ((S.card : ℤ) : ℝ) ≤ ((⌊D⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast h4
  push_cast at h5
  linarith [Int.floor_le D]

theorem nat_card_of_diam (S : Finset ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ((b:ℝ) - a) ≤ D) : (S.card : ℝ) ≤ D + 1 := by
  have hinj : Set.InjOn (fun n : ℕ => (n:ℤ)) S := fun a _ b _ h => by simpa using h
  rw [← Finset.card_image_of_injOn hinj]
  apply int_card_of_diam _ D hD
  intro a ha b hb
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
  have := hS a' ha' b' hb'
  push_cast; exact this

/-- (1) number of bands hit: ≤ F'(B) − F'(A) + 2. -/
theorem bands_card (F' : ℝ → ℝ) (hm : Monotone F') (A B : ℕ) (hAB : A ≤ B) (P : ℕ → Prop)
    [DecidablePred P] :
    ((((Finset.Icc A B).filter P).image (fun n : ℕ => ⌊F' n⌋)).card : ℝ) ≤ F' B - F' A + 2 := by
  have hD : 0 ≤ F' B - F' A + 1 := by
    have := hm (show (A:ℝ) ≤ B by exact_mod_cast hAB); linarith
  have := int_card_of_diam (((Finset.Icc A B).filter P).image (fun n : ℕ => ⌊F' n⌋)) (F' B - F' A + 1) hD (by
    intro a ha b hb
    obtain ⟨n1, h1, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨n2, h2, rfl⟩ := Finset.mem_image.1 hb
    have i1 := Finset.mem_Icc.1 (Finset.mem_filter.1 h1).1
    have i2 := Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1
    have u1 := hm (show (A:ℝ) ≤ n1 by exact_mod_cast i1.1)
    have u2 := hm (show (n2:ℝ) ≤ B by exact_mod_cast i2.2)
    have f1 := Int.lt_floor_add_one (F' n1)
    have f2 := Int.floor_le (F' n2)
    linarith)
  linarith

/-- nearest-integer choice for a point outside every band. -/
noncomputable def kf (δ y : ℝ) : ℤ := if y - ⌊y⌋ < δ then ⌊y⌋ else ⌊y⌋ + 1

theorem bad_near (y δ : ℝ) (hbad : ¬ ∃ m : ℤ, (m:ℝ) + δ ≤ y ∧ y ≤ m + 1 - δ) :
    |y - kf δ y| < δ := by
  unfold kf
  have f1 := Int.floor_le y
  have f2 := Int.lt_floor_add_one y
  by_cases h : y - ⌊y⌋ < δ
  · rw [if_pos h, abs_of_nonneg (by linarith)]; exact h
  · rw [if_neg h]
    push_neg at h
    have : ¬ ((⌊y⌋:ℝ) + δ ≤ y ∧ y ≤ ⌊y⌋ + 1 - δ) := fun hh => hbad ⟨⌊y⌋, hh⟩
    have h3 : y > ⌊y⌋ + 1 - δ := by
      by_contra hc; push_neg at hc; exact this ⟨by linarith, hc⟩
    push_cast
    rw [abs_lt]; constructor <;> linarith

/-- (2) bad points: #bad ≤ #K · (2δ/λ + 1), K = set of nearest integers k. Needs F'' ≥ λ > 0 globally. -/
theorem bad_card (F' F'' : ℝ → ℝ) (hF' : ∀ x, HasDerivAt F' (F'' x) x) (lam δ : ℝ) (hlam : 0 < lam)
    (hδ : 0 ≤ δ) (hF'' : ∀ x, lam ≤ F'' x) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ¬ ∃ m : ℤ, (m:ℝ) + δ ≤ F' n ∧ F' n ≤ m + 1 - δ) :
    (S.card : ℝ) ≤ ((S.image (fun n : ℕ => kf δ (F' n))).card : ℝ) * (2 * δ / lam + 1) := by
  rw [Finset.card_eq_sum_card_image (fun n : ℕ => kf δ (F' n)) S]
  push_cast
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro k _
  apply nat_card_of_diam _ _ (by positivity)
  intro a ha b hb
  have ha' := Finset.mem_filter.1 ha
  have hb' := Finset.mem_filter.1 hb
  have na := bad_near (F' a) δ (hS a ha'.1)
  have nb := bad_near (F' b) δ (hS b hb'.1)
  rw [ha'.2] at na; rw [hb'.2] at nb
  have := Im_diam F' F'' hF' lam δ k hlam hF'' a b na nb
  exact le_trans (le_abs_self _) this


theorem slope_upper_Icc (G H : ℝ → ℝ) (a b mu : ℝ) (hab : a ≤ b)
    (hG : ∀ x, HasDerivAt G (H x) x) (hH : ∀ x ∈ Set.Icc a b, H x ≤ mu) :
    G b - G a ≤ mu * (b - a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  have hcont : Continuous G := continuous_iff_continuousAt.2 (fun z => (hG z).continuousAt)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope G H h hcont.continuousOn (fun z _ => hG z)
  have hpos : 0 < b - a := by linarith
  have : G b - G a = H c * (b - a) := by rw [hcd]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (hH c ⟨hc.1.le, hc.2.le⟩) hpos.le

theorem m_count (G : ℝ → ℝ) (a b R δ : ℝ) (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hmono : MonotoneOn G (Set.Icc a b)) (hR : G b - G a ≤ R)
    (S : Finset ℤ) (hS : ∀ m ∈ S, ∃ t ∈ Set.Icc a b, |G t - m| < δ) :
    (S.card : ℝ) ≤ R + 2 * δ + 1 := by
  have hRnn : 0 ≤ R := by
    have := hmono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab; linarith
  have key := int_card_of_diam S (R + 2 * δ) (by linarith) (by
    intro m1 h1 m2 h2
    obtain ⟨t1, ht1, e1⟩ := hS m1 h1
    obtain ⟨t2, ht2, e2⟩ := hS m2 h2
    have u1 := abs_lt.1 e1; have u2 := abs_lt.1 e2
    have ga : G a ≤ G t1 := hmono ⟨le_refl a, hab⟩ ht1 ht1.1
    have gb : G t2 ≤ G b := hmono ht2 ⟨hab, le_refl b⟩ ht2.2
    linarith)
  linarith

/-- combined form used in lem:vdC2: G = f', f'' ≤ αλ on [a,b], f' monotone. -/
theorem vdC2_arith (A M s : ℝ) (hA : 0 ≤ A) (hM0 : 0 ≤ M) (hs : 0 < s) (hs2 : s ≤ 1/2)
    (hM : M ≤ A * s^2 + 2) :
    M * (2 * s / s^2 + 1) + (M + 1) * (2 / (π * s)) ≤ 4 * A * s + 9 / s := by
  have hpi : 3 < π := pi_gt_three
  set p := 2 / π with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  have e1 : 2 * s / s^2 = 2 / s := by field_simp
  have e2 : 2 / (π * s) = p / s := by rw [hp]; field_simp
  rw [e1, e2]
  have key : M * (2 + s) + (M + 1) * p ≤ 4 * A * s^2 + 9 := by
    have h1 : M * (2 + s + p) ≤ (A * s^2 + 2) * (2 + s + p) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    have h2 : A * s^2 * (2 + s + p) ≤ A * s^2 * (7/2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have lhs : M * (2 / s + 1) + (M + 1) * (p / s) = (M * (2 + s) + (M + 1) * p) / s := by
    field_simp
  have rhs : 4 * A * s + 9 / s = (4 * A * s^2 + 9) / s := by field_simp
  rw [lhs, rhs]
  exact div_le_div_of_nonneg_right key hs.le



/-! Q91f-c3b: lem:vdC2 (van der Corput second-derivative test), case λ ≤ 1/4, integer endpoints. -/
theorem tan_le_inv (s : ℝ) (hs : 0 < s) (hs2 : s ≤ 1/2) : tan (π/2 - π*s/2) ≤ 2 / (π * s) := by
  have hp := Real.pi_pos
  have hx : 0 < π*s/2 := by positivity
  have hx2 : π*s/2 < π/2 := by nlinarith
  rw [Real.tan_pi_div_two_sub]
  have ht := Real.lt_tan hx hx2
  have : (tan (π*s/2))⁻¹ ≤ (π*s/2)⁻¹ := inv_anti₀ hx ht.le
  calc (tan (π*s/2))⁻¹ ≤ (π*s/2)⁻¹ := this
    _ = 2 / (π * s) := by field_simp

open Classical in
theorem vdC2_lean (F F' F'' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : ∀ x, HasDerivAt F' (F'' x) x) (A B : ℕ) (hAB : A ≤ B) (lam α : ℝ) (hlam : 0 < lam)
    (hlam4 : lam ≤ 1/4) (hα : 1 ≤ α) (hlow : ∀ x, lam ≤ F'' x)
    (hup : ∀ x ∈ Set.Icc (A:ℝ) B, F'' x ≤ α * lam) :
    ‖∑ n ∈ Finset.Icc A B, Complex.exp (((2*π*F n : ℝ) : ℂ) * Complex.I)‖
      ≤ 4 * α * ((B:ℝ) - A) * Real.sqrt lam + 9 / Real.sqrt lam := by
  set s := Real.sqrt lam with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hlam
  have hs2 : s ≤ 1/2 := by
    rw [hsdef, show (1/2:ℝ) = Real.sqrt (1/4) by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlam4
  have hss : s^2 = lam := Real.sq_sqrt hlam.le
  have hmono : Monotone F' := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · have := slope_lower F' F'' hF' lam hlow x y h; nlinarith
  have hABr : (A:ℝ) ≤ B := by exact_mod_cast hAB
  have hR : F' B - F' A ≤ α * lam * ((B:ℝ) - A) := slope_upper_Icc F' F'' A B _ hABr hF' hup
  set Aa := α * ((B:ℝ) - A)
  have hAa : 0 ≤ Aa := mul_nonneg (by linarith) (by linarith)
  have hR' : F' B - F' A ≤ Aa * s^2 := by rw [hss]; nlinarith
  set Mp := Aa * s^2 + 2
  have key := fibre_decomp F F' hF hmono A B s hs hs2
  set bad := (Finset.Icc A B).filter (fun n : ℕ => ¬ ∃ m : ℤ, (m:ℝ) + s ≤ F' n ∧ F' n ≤ m + 1 - s)
  have hbad := bad_card F' F'' hF' lam s hlam hs.le hlow bad
    (fun n hn => (Finset.mem_filter.1 hn).2)
  have hK := m_count F' A B (F' B - F' A) s hABr hs.le (hmono.monotoneOn _) le_rfl
    (bad.image (fun n : ℕ => kf s (F' n))) (by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
      have hn' := Finset.mem_filter.1 hn
      have i := Finset.mem_Icc.1 hn'.1
      exact ⟨n, ⟨by exact_mod_cast i.1, by exact_mod_cast i.2⟩, bad_near _ _ hn'.2⟩)
  have hL := bands_card F' hmono A B hAB (fun n : ℕ => ∃ m : ℤ, (m:ℝ) + s ≤ F' n ∧ F' n ≤ m + 1 - s)
  have htan := tan_le_inv s hs hs2
  have harith := vdC2_arith Aa Mp s hAa (by positivity) hs hs2 le_rfl
  set kK := ((bad.image (fun n : ℕ => kf s (F' n))).card : ℝ)
  set kL : ℝ := ((((Finset.Icc A B).filter (fun n : ℕ => ∃ m : ℤ, (m:ℝ) + s ≤ F' n ∧ F' n ≤ m + 1 - s)).image
            (fun n : ℕ => ⌊F' n⌋)).card : ℝ)
  have hKM : kK ≤ Mp := by linarith
  have hLM : kL ≤ Mp := by linarith
  have hfac : 2 * s / lam + 1 = 2 * s / s^2 + 1 := by rw [hss]
  have ht1 := tan_ge_one s hs hs2
  have hkL0 : 0 ≤ kL := by positivity
  have hkK0 : 0 ≤ kK := by positivity
  have hq : 0 ≤ 2 * s / s^2 + 1 := by positivity
  have hpi : 0 < 2 / (π * s) := by have := Real.pi_pos; positivity
  have e1 : kK * (2 * s / lam + 1) ≤ Mp * (2 * s / s^2 + 1) := by
    rw [hfac]; exact mul_le_mul_of_nonneg_right hKM hq
  have e2 : kL * tan (π/2 - π*s/2) ≤ (Mp + 1) * (2 / (π * s)) := by
    calc kL * tan (π/2 - π*s/2) ≤ kL * (2 / (π * s)) := mul_le_mul_of_nonneg_left htan hkL0
      _ ≤ (Mp + 1) * (2 / (π * s)) := mul_le_mul_of_nonneg_right (by linarith) hpi.le
  have hfin : 4 * Aa * s + 9 / s = 4 * α * ((B:ℝ) - A) * s + 9 / s := by ring
  linarith




/-! Q94: the case λ ≤ −f'' ≤ αλ of lem:vdC2, by conjugation (apply vdC2_lean to −F). -/
open Classical in
theorem vdC2_lean_neg (F F' F'' : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : ∀ x, HasDerivAt F' (F'' x) x) (A B : ℕ) (hAB : A ≤ B) (lam α : ℝ) (hlam : 0 < lam)
    (hlam4 : lam ≤ 1/4) (hα : 1 ≤ α) (hlow : ∀ x, lam ≤ -F'' x)
    (hup : ∀ x ∈ Set.Icc (A:ℝ) B, -F'' x ≤ α * lam) :
    ‖∑ n ∈ Finset.Icc A B, Complex.exp (((2*π*F n : ℝ) : ℂ) * Complex.I)‖
      ≤ 4 * α * ((B:ℝ) - A) * Real.sqrt lam + 9 / Real.sqrt lam := by
  have key := vdC2_lean (fun x => -F x) (fun x => -F' x) (fun x => -F'' x)
    (fun x => (hF x).neg) (fun x => (hF' x).neg) A B hAB lam α hlam hlam4 hα hlow hup
  have hconj : (∑ n ∈ Finset.Icc A B, Complex.exp (((2*π*(-F n) : ℝ) : ℂ) * Complex.I)) =
      (starRingEnd ℂ) (∑ n ∈ Finset.Icc A B, Complex.exp (((2*π*F n : ℝ) : ℂ) * Complex.I)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hconj, Complex.norm_conj] at key
  exact key




/-! Q95: local Kusmin–Landau — derivative and monotonicity only on [N, N+M+1].
 Extend the sequence linearly past M+1 so θ_n is constant there, then kl_main. -/
theorem theta_local (F F' : ℝ → ℝ) (a : ℝ) (hF : ∀ x ∈ Set.Icc a (a+1), HasDerivAt F (F' x) x) :
    ∃ c ∈ Set.Ioo a (a+1), F' c = F (a+1) - F a := by
  have hcont : ContinuousOn F (Set.Icc a (a+1)) :=
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope F F' (by linarith : a < a+1) hcont
    (fun x hx => hF x (Set.Ioo_subset_Icc_self hx))
  rw [show a + 1 - a = 1 by ring, div_one] at hcd
  exact ⟨c, hc, hcd⟩

theorem kl_local (F F' : ℝ → ℝ) (N M : ℕ)
    (hF : ∀ x ∈ Set.Icc (N:ℝ) (N+M+1), HasDerivAt F (F' x) x)
    (hm : MonotoneOn F' (Set.Icc (N:ℝ) (N+M+1))) (m : ℤ) (l : ℝ) (hl : 0 < l)
    (hrange : ∀ x ∈ Set.Icc (N:ℝ) (N+M+1), (m:ℝ) + l ≤ F' x ∧ F' x ≤ m + 1 - l) :
    ‖∑ n ∈ Finset.range (M+2), Complex.exp (((2*π*F (N + n) : ℝ) : ℂ) * Complex.I)‖
      ≤ tan (π/2 - π*l/2) := by
  set d := F ((N:ℝ) + ((M+1 : ℕ):ℝ)) - F ((N:ℝ) + (M:ℕ))
  set g : ℕ → ℝ := fun n => F ((N:ℝ) + ((min n (M+1) : ℕ):ℝ)) + ((n:ℝ) - ((min n (M+1) : ℕ):ℝ)) * d
  -- θ_n for n ≤ M
  have hθlo : ∀ n ≤ M, g (n+1) - g n = F ((N:ℝ) + n + 1) - F ((N:ℝ) + n) := by
    intro n hn
    simp only [g]
    rw [min_eq_left (by omega : n + 1 ≤ M + 1), min_eq_left (by omega : n ≤ M + 1)]
    push_cast; ring_nf
  have hθhi : ∀ n, M ≤ n → g (n+1) - g n = d := by
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with h | h
    · subst h; rw [hθlo M le_rfl]; simp only [d]; push_cast; ring_nf
    · simp only [g]
      rw [min_eq_right (by omega : M + 1 ≤ n + 1), min_eq_right (by omega : M + 1 ≤ n)]
      push_cast; ring
  -- MVT points
  have hmvt : ∀ n ≤ M, ∃ c ∈ Set.Ioo ((N:ℝ)+n) ((N:ℝ)+n+1), F' c = g (n+1) - g n := by
    intro n hn
    rw [hθlo n hn]
    have hnM : (n:ℝ) ≤ M := by exact_mod_cast hn
    exact theta_local F F' ((N:ℝ)+n) (fun x hx => hF x ⟨by linarith [hx.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith [hx.2]⟩)
  have hmono : Monotone (fun n => g (n+1) - g n) := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases hn : n + 1 ≤ M
    · obtain ⟨c1, hc1, e1⟩ := hmvt n (by omega)
      obtain ⟨c2, hc2, e2⟩ := hmvt (n+1) hn
      have hnM : ((n:ℝ)+1) ≤ M := by exact_mod_cast hn
      have hc12 : c1 ≤ c2 := by push_cast at hc2; linarith [hc1.2, hc2.1]
      have m1 : c1 ∈ Set.Icc (N:ℝ) (N+M+1) := ⟨by linarith [hc1.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith [hc1.2]⟩
      have m2 : c2 ∈ Set.Icc (N:ℝ) (N+M+1) := ⟨by push_cast at hc2; linarith [hc2.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by push_cast at hc2; linarith [hc2.2]⟩
      have := hm m1 m2 hc12
      show g (n+1) - g n ≤ g (n+1+1) - g (n+1)
      linarith
    · push_neg at hn
      have h1 := hθhi n (by omega); have h2 := hθhi (n+1) (by omega)
      show g (n+1) - g n ≤ g (n+1+1) - g (n+1)
      linarith
  have key := kl_main g M m l hl (Or.inl hmono) (by
    intro n hn
    obtain ⟨c, hc, e⟩ := hmvt n hn
    have hnM : (n:ℝ) ≤ M := by exact_mod_cast hn
    rw [← e]
    exact hrange c ⟨by linarith [hc.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith [hc.2]⟩)
  convert key using 3 with n hn
  have hn' : n ≤ M + 1 := by have := Finset.mem_range.1 hn; omega
  simp only [g, min_eq_left hn', sub_self, zero_mul, add_zero]

#print axioms kl_local

