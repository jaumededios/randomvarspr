# Tail/OneLine.lean - Blueprint

## Role

`Tail/OneLine` is the contradiction-based line branch.
It turns a small-tail hypothesis into a lower bound on `finEps`.

## Public Exports

- `one_line_branch`
- `headSet_one_line_branch`

The rank-one algebra and denominator estimates may stay private to this file.

## Inputs

- `Head/HeadMatrix`
- `Tail/SignMismatch`
- `Core/FiniteModel`

## Boundary Rules

- This file should be entirely `Fin`-native.
- The specialization to the canonical head set should use `headSetFin`.
- No theorem here should depend on any removed padded-coefficient API.

## Explicit Dependencies

- `one_line_branch`
  - allowed project dependencies:
    `head_entry_bound_fin`,
    `fin_sign_mismatch_gluing`
- `headSet_one_line_branch`
  - allowed project dependencies:
    `one_line_branch`,
    `head_entry_bound_fin`,
    `headSetFin_card_le_dStar`

## Proof Spine

- use rank-one algebra to relate signed coefficient norms to the head matrix
- use head entry bounds to make the relevant signed head small
- convert the small-head and small-tail hypotheses into small `alpha` and `beta`
- apply the gluing theorem from `Tail/SignMismatch`
- contradict any attempt to keep `finEps` below `cLine`
