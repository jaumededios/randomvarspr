# Core/Defs.lean - Blueprint

## Role

`Core/Defs` is the algebraic and measure-theoretic bedrock of the project.
It owns the global constants, the finite `QuantitativeData` bundle, and the raw
norm and concentration definitions used everywhere else.

## Public Exports

- `QuantitativeData`
- `QuantitativeData.aestronglyMeasurable`
- `K`, `theta`, `s0`, `lambda`, `dStar`, `cCross`, `cLine`, `cOrth`, `Cexplicit`
- `theta_eq`, `s0_eq`, `lambda_eq`, `lambda_sq`
- `randL1Norm`, `randL2Sq`, `randL2Norm`
- `randL1Norm_nonneg`, `randL2Sq_nonneg`
- `linComb`, `eps`, `modulusGap`, `phaseDistance`
- `smallBallMass`, `concFn`

`Core/Defs` should not export any head/tail geometry, matrix geometry, block
parameters, sign combinatorics, or concentration theorems.

## Explicit Dependencies

- Every export in this file is primitive from the project point of view.
- No theorem in this file should depend on any other project theorem.
- Downstream files may treat this file as axiomatic setup.

## Boundary Rules

- No theorem here should mention the one-dimensional block decomposition.
- No theorem here should mention product spaces, sign averages, or active-count
  events.
- No theorem here should be introduced only as a convenience wrapper for one
  downstream file.
