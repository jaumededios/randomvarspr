# OneD/Blocks.lean - Blueprint

## Role

`OneD/Blocks` owns the finite block partition used in the one-dimensional
anti-concentration proof.

## Public Exports

- `M`
- `etaBlock`
- `lambda0`
- `r0`
- `four_etaBlock_M`
- `exists_block_partition_with_bounds`

## Explicit Dependencies

- Every public declaration in this file may depend only on `Core/Defs` and
  `Core/FiniteModel`.
- No theorem here may depend on `IndicatorTails`, `ElementaryBounds`, or any
  Rademacher file.

## Why This Boundary Exists

The block partition is a structural preprocessing step. It is not yet the
concentration argument. Separating it keeps the later probabilistic file focused
on the actual measure estimates.

## Boundary Rules

- This file should not own any product-space symmetrization.
- This file should not own the active-count probability estimates.
- This file should not own the final `concFn` corollaries.

It should only produce the decomposition and the numeric parameters consumed
downstream.
