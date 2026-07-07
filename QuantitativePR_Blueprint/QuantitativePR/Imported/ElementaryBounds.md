# Imported/ElementaryBounds.lean - Blueprint

## Role

`Imported/ElementaryBounds` packages the project-local lower-bound machinery
that is not specific to head matrices, tail gluing, or concentration assembly.

## Public Exports

- `exists_linear_probe`
- `exists_quadratic_probe`
- `finite_indep_sum_l1_lower`
- `two_sided_mass_of_mean_zero`
- `finite_projected_sum_two_sided_mass`

## Inputs

- analytic identities from `L2Theory`
- product-space symmetrization from `Symmetrization`
- symmetric lower bounds from `Rademacher/SymmetricSums`

## Explicit Dependencies

- `exists_linear_probe`
  - allowed project dependencies: none beyond `Core/Defs`
- `exists_quadratic_probe`
  - allowed project dependencies: none beyond `Core/Defs`
- `probe_entry_bound_constant`
  - allowed project dependencies: none beyond `Core/Defs`
- `finite_indep_sum_l1_lower`
  - allowed project dependencies:
    `iIndepFun_differences`,
    `desymmetrization_l1_bound`,
    `symmetric_khintchine_l1_l2`
- `two_sided_mass_of_mean_zero`
  - allowed project dependencies: none beyond `Core/Defs`
- `finite_projected_sum_two_sided_mass`
  - allowed project dependencies:
    `finite_indep_sum_l1_lower`,
    `randL2Sq_finLinComb_eq`,
    `two_sided_mass_of_mean_zero`

## Why This Boundary Exists

This file is where the core local tools are turned into reusable lower bounds:

- probe functions for single coordinates
- desymmetrization from non-symmetric to symmetric finite sums
- Paley-Zygmund style two-sided mass estimates

It should not own the head-entry bookkeeping and it should not own the block
partition or active-count machinery.

## Key Structural Decision

`finite_indep_sum_l1_lower` should explicitly use

- `iIndepFun_differences` from `Imported/Symmetrization`
- `symmetric_khintchine_l1_l2` from `Imported/Rademacher/SymmetricSums`

That is the proof-transfer-friendly path for the rebuild.
