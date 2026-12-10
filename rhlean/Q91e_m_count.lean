import Mathlib
/-! Q91e: lem:vdC2, number of m with I_m ∩ [a,b] ≠ ∅.
 (1) G' ≤ μ on [a,b] (MVT) ⇒ G b − G a ≤ μ (b − a);
 (2) G monotone on [a,b], G b − G a ≤ R ⇒ #{m ∈ ℤ : ∃ t∈[a,b], |G t − m| < δ} ≤ R + 2δ + 1. -/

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

/-- the set of m: any finite set of integers m each δ-close to a value of G on [a,b]. -/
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
theorem m_count_vdC2 (G H : ℝ → ℝ) (a b al lam δ : ℝ) (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hG : ∀ x, HasDerivAt G (H x) x) (hH : ∀ x ∈ Set.Icc a b, H x ≤ al * lam)
    (hmono : MonotoneOn G (Set.Icc a b))
    (S : Finset ℤ) (hS : ∀ m ∈ S, ∃ t ∈ Set.Icc a b, |G t - m| < δ) :
    (S.card : ℝ) ≤ al * lam * (b - a) + 2 * δ + 1 :=
  m_count G a b _ δ hab hδ hmono (slope_upper_Icc G H a b _ hab hG hH) S hS

#print axioms m_count_vdC2
