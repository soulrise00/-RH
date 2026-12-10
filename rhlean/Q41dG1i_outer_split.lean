import Mathlib
open Real MeasureTheory Set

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

#print axioms outer_split
