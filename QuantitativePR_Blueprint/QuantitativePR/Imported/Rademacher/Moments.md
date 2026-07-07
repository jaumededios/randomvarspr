# Imported/Rademacher/Moments.lean - Blueprint

## Role

`Imported/Rademacher/Moments` contains the deterministic moment computation for
finite Rademacher sums.

## Public Exports

- `rademacher_l1_lower`

The `L2 identity -> fourth moment -> L1 lower bound` spine may stay private to
this file unless another file genuinely needs one of the intermediate theorems.

## Mathematical Spine

The point of this file is the purely deterministic chain

`L2 identity -> fourth moment bound -> lower L1 bound`.

Nothing in this file should depend on probabilistic sign invariance. It is a
statement about averaging over sign patterns in `Fin n -> Bool`.

## Explicit Dependencies

- `rademacher_l1_lower`
  - allowed project dependencies:
    `signed`,
    `weightedSignSum`,
    `weightedSignSum_split`,
    `sum_finSuccBool_split`

## Boundary Rules

- No `IdentDistrib` lemmas belong here.
- No `iIndepFun_differences`-type symmetrization belongs here.
- No probabilistic lift of the deterministic estimate belongs here.

That lift belongs one layer up in `SymmetricSums`.
