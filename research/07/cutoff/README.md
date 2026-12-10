# [07] first-cell cutoff: Lean 4 certificate

For each (x, D) in {(462, 226), (2048, 877), (3634, 1480)}, Lean proves for every natural number d that
`d^14 · log(2x)^2 ≤ x^13` if and only if `d ≤ D`.
The logarithm is the real natural logarithm. No logarithm enclosure is assumed:
the proof derives it with Mathlib's finite Taylor remainder
`Real.abs_log_sub_add_sum_range_le`, then checks the rational inequalities and uses monotonicity.

Scope: this checks the three divisor cutoff decisions used by the published first-cell numerical certificate.
It does not check the node construction, Möbius/spline summation, the three measured signs,
the paper's full theorem, or an infinite-scale estimate. The published numerical certificate is
https://github.com/soulrise00/-RH/blob/main/docs/research-07/07-paper/first-cell-certificate.md.

## Replay

With elan installed, inside this directory run:
```sh
lake exe cache get
lake env lean -o Cutoff.olean Cutoff.lean
lake env lean --run Replay.lean Cutoff.olean
```

Pinned: Lean 4.19.0; Mathlib v4.19.0 (c44e0c8ee63ca166450922a373c7409c5d26b00b).
The three export statements use propext, Classical.choice, and Quot.sound.
The second log records a scoped replay of all 11 local declarations (including 10 theorem declarations,
two compiler-generated). This does not replay imported Mathlib proofs.
