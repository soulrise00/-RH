import Mathlib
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

#print axioms remove_simple_pole
#print axioms dslope_differentiableOn

