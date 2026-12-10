import Mathlib.Tactic
import Mathlib.Data.Real.Basic

namespace Prime07

-- Algebra in the signed-mass decomposition; the supplied variables
-- are the sums of the positive and absolute negative weights.
theorem signedMassAlgebra (p n diag : ℝ) :
    let absMass := p + n
    let residual := p - n
    let positive := p ^ 2 + n ^ 2 - diag
    let negative := 2 * p * n
    2 * positive = absMass ^ 2 + residual ^ 2 - 2 * diag ∧
    2 * negative = absMass ^ 2 - residual ^ 2 := by
  dsimp
  constructor <;> ring

theorem energySplit (residual diag : ℝ) :
    residual ^ 2 = diag + (residual ^ 2 - diag) := by ring

-- Numerical margin in Theorem 8.6, given its spectral and diagonal inputs.
-- This scalar statement does not establish either analytic input.
theorem scalarMargin (energy diagonal : ℝ)
    (hE : energy ≤ 1 / 64) (hD : 1 / 10 < diagonal) :
    energy - diagonal < -(27 / 320) ∧ -(27 / 320 : ℝ) < -(1 / 12) := by
  constructor
  · linarith
  · norm_num

theorem correctionConstantSq (k : ℝ) : (k / 16) ^ 2 = k ^ 2 / 256 := by ring
end Prime07

#print axioms Prime07.signedMassAlgebra
#print axioms Prime07.energySplit
#print axioms Prime07.scalarMargin
#print axioms Prime07.correctionConstantSq
