# Head/HeadMatrix.lean - Blueprint

## Role

`Head/HeadMatrix` is the finite-dimensional head-dominance module.
It turns probe constructions and Frobenius control into the line-branch lower
bound on `finEps`.

## Public Exports

- `head_entry_bound_fin`
- `head_dominant_lower_bound_fin`
- `threshold_head_lower_bound_fin`

## Inputs

- `Core/FiniteModel` for the canonical finite API
- `Imported/L2Theory` for L2 identities and disjoint-sum independence
- `Imported/ElementaryBounds` for the linear and quadratic probes

The probe-factorization lemmas and the Frobenius algebra may stay private to
this file unless another file genuinely needs them.

## Explicit Dependencies

- `head_entry_bound_fin`
  - allowed project dependencies:
    `exists_linear_probe`,
    `exists_quadratic_probe`,
    `probe_entry_bound_constant`,
    `indepFun_finLinComb_disjoint`
- `head_dominant_lower_bound_fin`
  - allowed project dependencies:
    `head_entry_bound_fin`
- `threshold_head_lower_bound_fin`
  - allowed project dependencies:
    `head_dominant_lower_bound_fin`,
    `headSetFin_card_le_dStar`

## Boundary Rules

- This file should not own the definition of `linCombFin` or `epsFin`; those are
  now `finLinComb` and `finEps` from `Core/FiniteModel`.
- This file should not carry manual support-conversion arguments. It should
  consume `headSetFin`.
- This file should expose head-entry control in the finite model itself.

## Proof Spine

- factor single-coordinate probes through independence
- bound each head entry by `K * finEps`
- combine Frobenius lower control with entrywise upper control
- conclude `finEps >= 1 / (card(H) * K)` and specialize to `headSetFin`
