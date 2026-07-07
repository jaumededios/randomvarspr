# Main/UniformAB.lean - Blueprint

## Role

`Main/UniformAB` is the top-level assembly layer.
It should express only the tail dichotomy, the two branch calls, and the final
constant packaging.

## Inputs

- `Tail/OneLine`
- `OneD/Cross`
- the finite-model API from `Core/FiniteModel`

## What This File Should Own

- the arithmetic dichotomy on the two signed tails
- the call to the one-line branch
- the final deduction
  `cOrth <= finModulusGap`

## What This File Should Not Own

- block partition lemmas
- active-count estimates
- sign-flip invariance
- probe constructions
- canonical head-set geometric facts such as the `lambda` tail bound

## Public Exports

- `orthogonal_eps_lower_bound`
- `orthogonal_modulus_lower_bound`

The dichotomy lemma and any local arithmetic wrappers may stay private to this
file.

## Explicit Dependencies

- `orthogonal_eps_lower_bound`
  - allowed project dependencies:
    `headSet_one_line_branch`,
    `diffuse_cross_branch_fin`,
    `headSetFin_tail_max_le_lambda`
- `orthogonal_modulus_lower_bound`
  - allowed project dependencies:
    `orthogonal_eps_lower_bound`,
    `finEps_le_two_mul_finModulusGap`

## Proof Spine

1. prove the tail dichotomy
2. in the diffuse case, call `OneD/Cross.diffuse_cross_branch_fin`
3. in the concentrated case, call `Tail/OneLine`
4. combine the two lower bounds into `min(cCross, cLine) <= finEps`
5. convert `finEps` to `finModulusGap` using `Imported/L2Theory`

## Signature Consequence

`Main/UniformAB` should not re-introduce any removed padded-coefficient API,
local re-proofs of head-set geometry, or private cross helpers from the old WIP
layout. If those still appear here, the lower interfaces are not frozen tightly
enough.
