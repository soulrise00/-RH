# What is verified

The attached mathematics and guides are distinguished from a small auxiliary Lean formalization:

| Check | Scope |
| --- | --- |
| `signedMassAlgebra` | Signed-mass scalar equalities after writing the signed and absolute sums as a difference and a sum. |
| `energySplit` | Algebraic diagonal-plus-cross-term identity once the residual and diagonal are fixed. |
| `scalarMargin` | Numerical margin used in Theorem 8.6, given the stated energy and diagonal inequalities as hypotheses. |
| `correctionConstantSq` | Squaring the scalar normalization factor in the correction energy. |
| `verify_exact.py` | Exact integer-interval calculations for three points of the first sampling cell; separate from the Lean proof. |

Lean does not formalize the derivation of the spectral or diagonal estimates, the global analytic criterion, the finite interval implementation, or an unconditional bound for the true cross-term. An editorial or numerical check is not peer review.

```sh
lake exe cache get
bash verification/verify.sh
```

Lean version: see `lean-toolchain`; dependencies are locked in `lake-manifest.json`.
