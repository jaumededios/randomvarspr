# Imported/Rademacher/Basic.lean - Blueprint

## Role

`Imported/Rademacher/Basic` is the deterministic sign-vector utility layer.
It contains only the objects and reindexing lemmas that are shared by the
Rademacher moment proofs and the Sperner combinatorics.

## Public Exports

- `signed`
- `weightedSignSum`
- `finSuccBoolEquiv`
- `weightedSignSum_split`
- `sum_finSuccBool_split`

## Explicit Dependencies

- Every public declaration in this file may depend only on `Core/Defs`.
- No theorem here may depend on `Moments`, `Sperner`, or `SignInvariance`.

## Boundary Rules

- No probabilistic statements belong here.
- No joint-distribution or `IdentDistrib` results belong here.
- No product-space difference constructions belong here.

## Why This Layer Exists

Both the Khintchine-style moment argument and the Sperner antichain argument
work pointwise over sign patterns. They need the same sign algebra, but not the
same theorems. This file keeps that common infrastructure small and stable.
