# Imported/L2Theory.lean - Blueprint

## Role

`Imported/L2Theory` is the analytic utility layer.
It should contain the identities and inequalities that are reused across
head, tail, and concentration arguments but do not depend on product-space
symmetrization or sign combinatorics.

## Public Exports

- `xi_integrable`
- `xi_sq_integrable`
- `xi_mul_integrable`
- `randL2Sq_finLinComb_eq`
- `finEps_le_two_mul_finModulusGap`
- `sq_integral_le_integral_sq`
- `sq_integral_le_integral_sq_of_nonneg`
- `concFn_add_indep_le`
- `indepFun_finLinComb_disjoint`

## Explicit Dependencies

- Every theorem in this file may depend only on `Core/Defs` and
  `Core/FiniteModel`.
- No theorem here may depend on `Imported/Symmetrization`,
  `Imported/IndicatorTails`, or any Rademacher file.
- `indepFun_finLinComb_disjoint` is the only public independence transport that
  downstream files should use for disjoint finite supports.

## Boundary Rules

- No product-space difference constructions belong here.
- No Bool/sign-vector combinatorics belong here.
- No Bernoulli counting lemmas belong here.
- If a later proof only needs orthogonality, Jensen, Cauchy-Schwarz, or
  concentration monotonicity under adding an independent remainder, it should
  depend on this file and nothing deeper.

## Why This Layer Is Upstream

Several improvements already point in this direction:

- derive integrability from `QuantitativeData` once
- keep the finite API canonical
- factor out independence of disjoint finite sums

Those simplifications pay off everywhere, so this layer should stabilize before
the Rademacher or concentration rebuild.
