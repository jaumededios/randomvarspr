# OneD/Cross.lean - Blueprint

## Role

`OneD/Cross` packages the concentration corollaries used by the diffuse-tail
branch in `Main/UniformAB`.

## Public Exports

This file should expose the exact cross-branch API that `Main/UniformAB`
consumes. The target public surface is:

```lean
theorem cross_anticoncentration_fin
    {A B : ℝ} (qd : QuantitativeData A B)
    (hA : 0 < A) (hB : B < 1)
    {n : ℕ} (s : ℝ) (c d : Fin n → ℝ)
    (hs_pos : 0 < s)
    (hsc : s ≤ ∑ i, c i ^ (2 : ℕ))
    (hsd : s ≤ ∑ i, d i ^ (2 : ℕ))
    (hmaxc : ∀ i, |c i| ≤ lambda0 A s)
    (hmaxd : ∀ i, |d i| ≤ lambda0 A s) :
    (1 : ℝ) / 4 ≤ (qd.μ {ω |
      r0 A s < min (|finLinComb qd c ω|) (|finLinComb qd d ω|)}).toReal

theorem diffuse_cross_branch_fin
    {A B : ℝ} (qd : QuantitativeData A B)
    (hA : 0 < A) (hB : B < 1)
    {n : ℕ} (H : Finset (Fin n)) (a b : Fin n → ℝ)
    (hMinus : 16 * s0 A ≤ ∑ i, (tailCoeff H a i - tailCoeff H b i) ^ (2 : ℕ))
    (hPlus : 16 * s0 A ≤ ∑ i, (tailCoeff H a i + tailCoeff H b i) ^ (2 : ℕ))
    (hMax : ∀ i, max (|tailCoeff H a i|) (|tailCoeff H b i|) ≤ lambda A)
    (haNorm : ∑ i, a i ^ (2 : ℕ) = 1)
    (hbNorm : ∑ i, b i ^ (2 : ℕ) = 1)
    (hab : ∑ i, a i * b i = 0) :
    finEps qd a b ≥ cCross A
```

The second theorem is the architectural freeze. The diffuse cross branch should
move out of `Main/UniformAB`; `UniformAB` should only call it.

## Explicit Dependencies

- `cross_anticoncentration_fin`
  - allowed project dependencies:
    `concentration_finitary`
- `diffuse_cross_branch_fin`
  - allowed project dependencies:
    `cross_anticoncentration_fin`

## Expected Internal Helpers

These can stay local to `OneD/Cross`, but they should no longer live in
`Main/UniformAB`:

- `cross_shifted_min_sq_lower`
- `finEps_ge_two_cross_min_sq`
- `eps_ge_two_r0_div4_sq`

## Boundary Rules

- This file should not reconstruct the block partition.
- This file should not repeat the finite concentration proof.
- It should expose exactly the cross-branch interface needed upstairs.

## Why This Boundary Exists

`UniformAB` should not depend on the internal mechanics of the concentration
proof. It only needs the corollaries that say two diffuse tails force a
nontrivial lower bound on `finEps`.
