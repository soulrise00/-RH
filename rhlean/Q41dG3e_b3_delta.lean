import Mathlib
open Complex Set Metric Filter Topology

/-- Q41c (i): for ρ₁ ≠ ρ₂ with Re ρ₁ + Re ρ₂ ≠ 2α, at most one t ∈ ℝ makes α+it equidistant. -/
theorem equidist_subsingleton (α : ℝ) (ρ₁ ρ₂ : ℂ) (hne : ρ₁ ≠ ρ₂) (hsum : ρ₁.re + ρ₂.re ≠ 2 * α) :
    {t : ℝ | ‖((α:ℂ) + t * I) - ρ₁‖ = ‖((α:ℂ) + t * I) - ρ₂‖}.Subsingleton := by
  have key : ∀ t : ℝ, ‖((α:ℂ) + t * I) - ρ₁‖ = ‖((α:ℂ) + t * I) - ρ₂‖ →
      (α - ρ₁.re)^2 + (t - ρ₁.im)^2 = (α - ρ₂.re)^2 + (t - ρ₂.im)^2 := by
    intro t h
    have h2 := congrArg (fun x : ℝ => x^2) h
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    simp at h2
    nlinarith [h2]
  intro t ht t' ht'
  have e1 := key t ht
  have e2 := key t' ht'
  by_cases hg : ρ₁.im = ρ₂.im
  · exfalso
    rw [hg] at e1
    have : (ρ₂.re - ρ₁.re) * (2*α - ρ₁.re - ρ₂.re) = 0 := by nlinarith [e1]
    rcases mul_eq_zero.mp this with h | h
    · exact hne (Complex.ext (by linarith) hg)
    · exact hsum (by linarith)
  · have : (t - t') * (2*ρ₂.im - 2*ρ₁.im) = 0 := by nlinarith [e1, e2]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd (by linarith : ρ₁.im = ρ₂.im) hg

/-- Q41c (ii): if Z is countable and Re ρ < α on Z (as for zeros of ζ with α > 1), the set of t
for which α+it is equidistant from two distinct points of Z is countable. -/
theorem bad_set_countable (α : ℝ) (Z : Set ℂ) (hZ : Z.Countable) (hre : ∀ ρ ∈ Z, ρ.re < α) :
    {t : ℝ | ∃ ρ₁ ∈ Z, ∃ ρ₂ ∈ Z, ρ₁ ≠ ρ₂ ∧
      ‖((α:ℂ) + t * I) - ρ₁‖ = ‖((α:ℂ) + t * I) - ρ₂‖}.Countable := by
  have hsub : {t : ℝ | ∃ ρ₁ ∈ Z, ∃ ρ₂ ∈ Z, ρ₁ ≠ ρ₂ ∧
      ‖((α:ℂ) + t * I) - ρ₁‖ = ‖((α:ℂ) + t * I) - ρ₂‖} ⊆
      ⋃ p ∈ Z ×ˢ Z, {t : ℝ | p.1 ≠ p.2 ∧ ‖((α:ℂ) + t * I) - p.1‖ = ‖((α:ℂ) + t * I) - p.2‖} := by
    rintro t ⟨ρ₁, h1, ρ₂, h2, hne, heq⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨(ρ₁, ρ₂), ⟨h1, h2⟩, hne, heq⟩
  refine Countable.mono hsub ((hZ.prod hZ).biUnion fun p hp => ?_)
  by_cases hne : p.1 ≠ p.2
  · have hs := equidist_subsingleton α p.1 p.2 hne (by
      have := hre _ hp.1; have := hre _ hp.2; intro h; linarith)
    refine Subsingleton.countable (hs.anti ?_)
    intro t ht
    exact ht.2
  · push Not at hne
    have : {t : ℝ | p.1 ≠ p.2 ∧ ‖((α:ℂ) + t * I) - p.1‖ = ‖((α:ℂ) + t * I) - p.2‖} = ∅ := by
      ext t; simp [hne]
    rw [this]; exact countable_empty

/-- Q41c (iii): in every nonempty open interval there is t such that α+it is not equidistant
from any two distinct points of Z (so its nearest point of Z, when one exists, is unique). -/
theorem exists_good_t (α : ℝ) (Z : Set ℂ) (hZ : Z.Countable) (hre : ∀ ρ ∈ Z, ρ.re < α)
    (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ ρ₁ ∈ Z, ∀ ρ₂ ∈ Z, ρ₁ ≠ ρ₂ →
      ‖((α:ℂ) + t * I) - ρ₁‖ ≠ ‖((α:ℂ) + t * I) - ρ₂‖ := by
  have hd := (bad_set_countable α Z hZ hre).dense_compl ℝ
  obtain ⟨t, ht1, ht2⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab)
  refine ⟨t, ht2, fun ρ₁ h1 ρ₂ h2 hne heq => ht1 ⟨ρ₁, h1, ρ₂, h2, hne, heq⟩⟩



/-- Q41d-0 (i): the zero set of an entire function that is not identically zero is discrete,
hence countable. -/
theorem zeros_discrete (f : ℂ → ℂ) (hf : Differentiable ℂ f) (x : ℂ) (hx : f x ≠ 0) :
    IsClosed (f ⁻¹' {0}) ∧ IsDiscrete (f ⁻¹' {0}) := by
  have hA : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have h := hA.preimage_zero_mem_codiscrete hx
  rw [isClosed_and_discrete_iff]
  intro z
  have h2 := (mem_codiscreteWithin.mp h) z (mem_univ z)
  simpa [sdiff_compl] using h2

theorem zeros_countable (f : ℂ → ℂ) (hf : Differentiable ℂ f) (x : ℂ) (hx : f x ≠ 0) :
    (f ⁻¹' {0}).Countable := by
  have hd := (zeros_discrete f hf x hx).2
  have := hd.to_subtype
  have : TopologicalSpace.SeparableSpace (f ⁻¹' {0}) := inferInstance
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp this)

/-- Q41d-0 (ii): a nearest zero exists. -/
theorem exists_nearest_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s : ℂ)
    (hne : (f ⁻¹' {0}).Nonempty) :
    ∃ ρ ∈ f ⁻¹' {0}, infDist s (f ⁻¹' {0}) = dist s ρ :=
  (isClosed_singleton.preimage hf.continuous).exists_infDist_eq_dist hne s

/-- Q41d-0 (iii): t ↦ dist(α+it, Z) is 1-Lipschitz. -/
theorem infDist_vertical_lipschitz (α : ℝ) (Z : Set ℂ) (t t' : ℝ) :
    |infDist ((α:ℂ) + t * I) Z - infDist ((α:ℂ) + t' * I) Z| ≤ |t - t'| := by
  have h := (lipschitz_infDist_pt Z).dist_le_mul ((α:ℂ) + t * I) ((α:ℂ) + t' * I)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  refine h.trans (le_of_eq ?_)
  rw [Complex.dist_eq]
  have : (α:ℂ) + t * I - ((α:ℂ) + t' * I) = ((t - t' : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]



lemma Z1_ne_zero_of_one_le_re' {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · intro h
    apply riemannZeta_ne_zero_of_one_le_re hs
    rw [riemannZeta_eq_inv_sub_mul h1, h, mul_zero]

lemma zeta1_trivial (n : ℕ) : riemannZeta₁ (-2 * ((n:ℂ) + 1)) = 0 := by
  have hne : (-2 * ((n:ℂ) + 1)) ≠ 1 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hz := riemannZeta_neg_two_mul_nat_add_one n
  have hsub : (-2 * ((n:ℂ) + 1)) - 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [riemannZeta_eq_inv_sub_mul hne] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact absurd (inv_eq_zero.mp h) hsub
  · exact h


/-- Q41d-1: thm:Gint step (2) instantiated with ζ₁ = (s-1)ζ. For α > 1 and a < b there is
t ∈ (a,b), a zero ρ of ζ₁ nearest to α+it, and r' > |α+it-ρ| with r' ≤ |α+it-ρ'| for every
other zero ρ'. -/
theorem zeta1_isolated_nearest (α : ℝ) (hα : 1 < α) (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      ∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ' := by
  set Z := riemannZeta₁ ⁻¹' {0} with hZdef
  have h2 : riemannZeta₁ 2 ≠ 0 := Z1_ne_zero_of_one_le_re' (by norm_num)
  have hdisc := zeros_discrete riemannZeta₁ differentiable_riemannZeta₁ 2 h2
  have hcount := zeros_countable riemannZeta₁ differentiable_riemannZeta₁ 2 h2
  have hre : ∀ ρ ∈ Z, ρ.re < α := by
    intro ρ hρ
    by_contra h
    exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) hρ
  obtain ⟨t, ht, hgood⟩ := exists_good_t α Z hcount hre a b hab
  set s : ℂ := (α:ℂ) + t * I
  have hm2 : (-2:ℂ) ∈ Z := by
    have := zeta1_trivial 0
    simp only [Nat.cast_zero, zero_add, mul_one] at this
    exact this
  have hm4 : (-4:ℂ) ∈ Z := by
    have := zeta1_trivial 1
    norm_num at this
    exact this
  obtain ⟨ρ, hρ, hρd⟩ := hdisc.1.exists_infDist_eq_dist ⟨_, hm2⟩ s
  set Z' := Z \ {ρ}
  have hZ'c : IsClosed Z' := isClosed_of_subset_discrete_closed sdiff_subset hdisc.2 hdisc.1
  have hZ'ne : Z'.Nonempty := by
    by_cases h : ρ = -2
    · exact ⟨-4, hm4, by rw [h]; norm_num⟩
    · exact ⟨-2, hm2, fun e => h (Eq.symm e)⟩
  obtain ⟨ρ2, hρ2, hρ2d⟩ := hZ'c.exists_infDist_eq_dist hZ'ne s
  refine ⟨t, ht, ρ, hρ, dist s ρ2, ?_, ?_⟩
  · have hle : dist s ρ ≤ dist s ρ2 := by rw [← hρd]; exact infDist_le_dist_of_mem hρ2.1
    have hne : dist s ρ ≠ dist s ρ2 := by
      have := hgood ρ hρ ρ2 hρ2.1 (fun e => hρ2.2 e.symm)
      simpa [Complex.dist_eq] using this
    exact lt_of_le_of_ne hle hne
  · intro ρ' h0 hne
    rw [← hρ2d]
    exact infDist_le_dist_of_mem ⟨h0, hne⟩




/-- G3e(b)-2: the choice of t in thm:Gint step (2). Given a zero ρ0 with Re ρ0 > θ, there are t and a
nearest zero ρ to s_t=α+it, isolated with gap r', such that |s_t − ρ| < α − θ. -/
theorem zeta1_nearest_close (α θ : ℝ) (hα : 1 < α) (ρ0 : ℂ) (h0 : riemannZeta₁ ρ0 = 0)
    (hθ : θ < ρ0.re) :
    ∃ t : ℝ, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      (∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ') ∧
      dist ((α:ℂ) + t * I) ρ < α - θ := by
  set η := (ρ0.re - θ) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨t, ht, ρ, hρ, r', hd, hgap⟩ :=
    zeta1_isolated_nearest α hα (ρ0.im - η) (ρ0.im + η) (by linarith)
  refine ⟨t, ρ, hρ, r', hd, hgap, ?_⟩
  have hre0 : ρ0.re < 1 := by
    by_contra h
    exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) h0
  have hle : dist ((α:ℂ) + t * I) ρ ≤ dist ((α:ℂ) + t * I) ρ0 := by
    by_cases hc : ρ0 = ρ
    · rw [hc]
    · exact le_trans hd.le (hgap ρ0 h0 hc)
  have hd0 : dist ((α:ℂ) + t * I) ρ0 ≤ |α - ρ0.re| + |t - ρ0.im| := by
    rw [Complex.dist_eq]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_of_eq ?_)
    simp
  have h1 : |α - ρ0.re| = α - ρ0.re := abs_of_pos (by linarith)
  have h2 : |t - ρ0.im| < η := by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  linarith



/-- helper: any zero ρ1 with α − Re ρ1 < T (and T>0) yields an isolated nearest zero within T of some s_t. -/
theorem close_of_zero (α T : ℝ) (hα : 1 < α) (ρ1 : ℂ) (h1 : riemannZeta₁ ρ1 = 0)
    (hT : α - ρ1.re < T) :
    ∃ t : ℝ, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      (∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ') ∧
      dist ((α:ℂ) + t * I) ρ < T := by
  set η := (T - (α - ρ1.re)) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨t, ht, ρ, hρ, r', hd, hgap⟩ :=
    zeta1_isolated_nearest α hα (ρ1.im - η) (ρ1.im + η) (by linarith)
  refine ⟨t, ρ, hρ, r', hd, hgap, ?_⟩
  have hre1 : ρ1.re < 1 := by
    by_contra h
    exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) h1
  have hle : dist ((α:ℂ) + t * I) ρ ≤ dist ((α:ℂ) + t * I) ρ1 := by
    by_cases hc : ρ1 = ρ
    · rw [hc]
    · exact le_trans hd.le (hgap ρ1 h1 hc)
  have hd0 : dist ((α:ℂ) + t * I) ρ1 ≤ |α - ρ1.re| + |t - ρ1.im| := by
    rw [Complex.dist_eq]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_of_eq ?_)
    simp
  have h1' : |α - ρ1.re| = α - ρ1.re := abs_of_pos (by linarith)
  have h2 : |t - ρ1.im| < η := by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  linarith

/-- G3e(b)-3: step (2) of thm:Gint in full: r(t) < min(δ0, α−θ), δ0 = dist(α, Z). -/
theorem zeta1_nearest_close_delta (α θ : ℝ) (hα : 1 < α) (hθ0 : 0 ≤ θ)
    (hreal : ∀ x : ℝ, 0 < x → x < 1 → riemannZeta₁ (x:ℂ) ≠ 0)
    (ρ0 : ℂ) (h0 : riemannZeta₁ ρ0 = 0) (hθ : θ < ρ0.re) :
    ∃ t : ℝ, ∃ ρ : ℂ, riemannZeta₁ ρ = 0 ∧ ∃ r' : ℝ,
      dist ((α:ℂ) + t * I) ρ < r' ∧
      (∀ ρ' : ℂ, riemannZeta₁ ρ' = 0 → ρ' ≠ ρ → r' ≤ dist ((α:ℂ) + t * I) ρ') ∧
      dist ((α:ℂ) + t * I) ρ < min (infDist (α:ℂ) (riemannZeta₁ ⁻¹' {0})) (α - θ) := by
  set Z := riemannZeta₁ ⁻¹' {0} with hZ
  set δ0 := infDist (α:ℂ) Z with hδ0
  have hre0 : ρ0.re < 1 := by
    by_contra h
    exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) h0
  by_cases hcase : α - ρ0.re < δ0
  · exact close_of_zero α _ hα ρ0 h0 (lt_min hcase (by linarith))
  · push Not at hcase
    have hZc : IsClosed Z := isClosed_singleton.preimage differentiable_riemannZeta₁.continuous
    obtain ⟨ρ1, hρ1, hd1⟩ := hZc.exists_infDist_eq_dist ⟨ρ0, h0⟩ (α:ℂ)
    have h1 : riemannZeta₁ ρ1 = 0 := hρ1
    have hre1 : ρ1.re < 1 := by
      by_contra h
      exact Z1_ne_zero_of_one_le_re' (by push Not at h; linarith) h1
    have hdist : dist (α:ℂ) ρ1 = ‖(α:ℂ) - ρ1‖ := Complex.dist_eq _ _
    have him : ρ1.im ≠ 0 := by
      intro hi
      have hρr : ρ1 = (ρ1.re : ℂ) := Complex.ext (by simp) (by rw [hi]; simp)
      by_cases hpos : 0 < ρ1.re
      · exact hreal ρ1.re hpos hre1 (by rw [← hρr]; exact h1)
      · push Not at hpos
        have : ‖(α:ℂ) - ρ1‖ = α - ρ1.re := by
          have e : (α:ℂ) - ρ1 = ((α - ρ1.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hi]
          rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have : δ0 = α - ρ1.re := by rw [hδ0, hd1, hdist, this]
        linarith
    have hlt : α - ρ1.re < δ0 := by
      have hz : ((α:ℂ) - ρ1).im ≠ 0 := by simp [him]
      have := Complex.abs_re_lt_norm.mpr hz
      have hre : ((α:ℂ) - ρ1).re = α - ρ1.re := by simp
      rw [hre, abs_of_pos (by linarith)] at this
      rw [hδ0, hd1, hdist]; exact this
    exact close_of_zero α _ hα ρ1 h1 (lt_min hlt (by linarith))

#print axioms zeta1_nearest_close_delta
