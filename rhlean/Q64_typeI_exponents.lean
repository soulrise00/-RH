import Mathlib
/-! Q64: Lean certificate for the exponent check of cor:typeI (replaces checks/q60b_typeI_vertex.py).
On the polytope 21/50≤δ≤5/8, 1/7≤ε≤3/8, 0≤κ≤1/10, δ+ε≤5/6−κ all four Type-I exponents are ≤ 1/2−κ. -/

theorem typeI_exponents (d e k : ℝ)
    (hd1 : 21/50 ≤ d) (hd2 : d ≤ 5/8) (he1 : 1/7 ≤ e) (he2 : e ≤ 3/8)
    (hk1 : 0 ≤ k) (hk2 : k ≤ 1/10) (hs : d + e ≤ 5/6 - k) :
    (3*(d+e) - 2 ≤ 1/2 - k) ∧
    (1/10 + d + 2*e - 1 ≤ 1/2 - k) ∧
    (1/10 + d/2 + 3/2*e - 1/2 ≤ 1/2 - k) ∧
    (1/20 + 3/2*d + 2*e - 1 ≤ 1/2 - k) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

#print axioms typeI_exponents
