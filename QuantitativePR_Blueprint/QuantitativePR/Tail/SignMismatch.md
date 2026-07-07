# Tail/SignMismatch.lean - Blueprint

## Role

`Tail/SignMismatch` is the gluing layer for the one-line branch.
It proves that if one signed head piece and the complementary signed tail piece
are both small, then `finEps` is already bounded below.

## Public Exports

- `alpha`
- `beta`
- `kappa`
- `fin_sign_mismatch_gluing`

## Inputs

- `Core/FiniteModel`
- `Imported/L2Theory`
- `Imported/ElementaryBounds`

## Boundary Rules

- This file should stay finite-dimensional.
- It should use `headSetFin` and the finite coefficient API directly.
- It should not own the head-entry estimates; those belong in `Head/HeadMatrix`.
- It should not own the one-line contradiction argument; that belongs in
  `Tail/OneLine`.

## Explicit Dependencies

- `alpha`
  - allowed project dependencies: none beyond `Core/FiniteModel`
- `beta`
  - allowed project dependencies: none beyond `Core/FiniteModel`
- `kappa`
  - allowed project dependencies: none beyond `Core/Defs`
- `fin_sign_mismatch_gluing`
  - allowed project dependencies:
    `finite_projected_sum_two_sided_mass`,
    `indepFun_finLinComb_disjoint`,
    `sq_integral_le_integral_sq`

The intermediate measure estimate may stay private if nothing downstream uses
it directly.

## Proof Spine

- split the signed sum into head and tail pieces
- factor the main term by independence of disjoint coordinate sets
- control the error terms by L2/Cauchy-Schwarz estimates
- conclude a clean gluing inequality from small `alpha` and `beta`
