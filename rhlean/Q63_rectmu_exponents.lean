import Mathlib
/-! Q63: Lean certificate for the exponent bookkeeping of prop:rectmu / lem:bilin
(case 4δ+3ε ≥ 3−κ), replacing the vertex enumeration of checks/q60c_vertex.py (ζ=1/20, c=1/2).
All nine term exponents are ≤ 1/2 − κ/2 on the whole polytope (linear, so linarith = Farkas certificate). -/

theorem rectmu_exponents (d e k n : ℝ)
    (hd1 : 21/50 ≤ d) (hd2 : d ≤ 5/8) (he1 : 1/7 ≤ e) (he2 : e ≤ 3/8)
    (hk1 : 0 ≤ k) (hk2 : k ≤ 1/10) (hs : d + e ≤ 4/5 - k) (h43 : 3 - k ≤ 4*d + 3*e)
    (hn1 : d/2 ≤ n) (hn2 : n ≤ d - 1/20) :
    let s := d + e; let m := s - n; let z : ℝ := 1/20
    (2*n + 3/2*m - 1 ≤ 1/2 - k/2) ∧            -- II.diag
    (5/2*s - 3/2 ≤ 1/2 - k/2) ∧                -- II.KL
    (m - n/2 ≤ 1/2 - k/2) ∧                    -- II.vdC1
    (m - n/4 ≤ 1/2 - k/2) ∧                    -- II.vdC2 = II.vdC3
    (3*s - 2 ≤ 1/2 - k/2) ∧                    -- I.KL
    (2*z + d + 2*e - 1 ≤ 1/2 - k/2) ∧          -- I.one
    (2*z + d/2 + 3/2*e - 1/2 ≤ 1/2 - k/2) ∧    -- I.mid
    (z + 3/2*d + 2*e - 1 ≤ 1/2 - k/2) := by    -- I.sqrtB
  intro s m z
  simp only [s, m, z]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

-- Axiom check: every theorem of this file should depend only on
-- propext, Classical.choice and Quot.sound.
#print axioms rectmu_exponents
