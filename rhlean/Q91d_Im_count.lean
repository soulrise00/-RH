import Mathlib
/-! Q91d: lem:vdC2, integer count in I_m = {t : |f'(t) − m| < δ}.
 (1) f'' ≥ λ > 0 ⇒ two points of I_m are at distance ≤ 2δ/λ;
 (2) a set of integers of diameter ≤ D has at most D+1 elements. -/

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

#print axioms Im_diam
#print axioms int_card_of_diam
