# OneD/Transfer.lean - Blueprint

## Role

`OneD/Transfer` converts the finite anti-concentration theorem into the
interface needed by the rest of the proof.

## Public Exports

- `concentration_finitary`

The main theorem to freeze here is:

```lean
theorem concentration_finitary
    {A B : ℝ} (qd : QuantitativeData A B)
    (hA : 0 < A) (hB : B < 1)
    {n : ℕ} (s : ℝ) (c : Fin n → ℝ)
    (hs_pos : 0 < s)
    (hs : s ≤ ∑ i, c i ^ (2 : ℕ))
    (hmax : ∀ i, |c i| ≤ lambda0 A s) :
    ∀ t : ℝ, smallBallMass qd.μ (finLinComb qd c) (r0 A s) t ≤ 3 / 8
```

## Inputs

- `OneD/FiniteConcentration`
- `Imported/L2Theory`
- `Imported/Symmetrization`

## Explicit Dependencies

- `concentration_finitary`
  - allowed project dependencies:
    `finite_concentration'`,
    `unsymmetrization_product_space`,
    `concFn_add_indep_le`

## Why This Boundary Exists

The finite probabilistic argument and the final transport steps are different
pieces of work:

- `FiniteConcentration` proves the hard estimate in a clean finite setting
- `Transfer` handles unsymmetrization and remainder control

Keeping them apart makes the finite theorem reusable and the transport layer
easy to audit.
