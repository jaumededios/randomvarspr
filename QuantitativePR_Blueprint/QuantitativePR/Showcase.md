# Showcase.lean - Blueprint

## Role

`Showcase` remains the thin public wrapper around the main theorem.
It should stay intentionally small even while the internal project structure is
rebuilt.

## Public Exports

- `StabilityConstant`
- `quantitative_orthogonal_lower_bound`

## Explicit Dependencies

- `quantitative_orthogonal_lower_bound`
  - allowed project dependencies:
    `orthogonal_modulus_lower_bound`

## Boundary Rules

- This file should construct `QuantitativeData` and call the theorem exported by
  `Main/UniformAB`.
- It should not know about block partitions, product-space symmetrization,
  sign-flip invariance, or head/tail bookkeeping.
- The public statement here may stay user-friendly, but it should not force any
  hidden architectural dependency back into `Main/UniformAB`.
