# Imported/IndicatorTails.lean - Blueprint

## Role

`Imported/IndicatorTails` owns Bernoulli and indicator-count concentration
lemmas used in the block argument.

## Public Exports

- `chebyshev_indicator_tail`
- `chebyshev_indicator_tail'`
- `chebyshev_active_count`
- `chebyshev_active_count'`

## Explicit Dependencies

- `chebyshev_indicator_tail`
  - allowed project dependencies: none beyond `Core/Defs`
- `chebyshev_indicator_tail'`
  - allowed project dependencies: `chebyshev_indicator_tail`
- `chebyshev_active_count'`
  - allowed project dependencies: `chebyshev_indicator_tail'`
- `chebyshev_active_count`
  - allowed project dependencies: `chebyshev_active_count'`

## Why This Boundary Exists

These lemmas do not depend on the specific geometry of the phase retrieval
problem. They are counting tools:

- define indicators of the active event
- estimate the expectation of the active count
- apply Chebyshev to show there are many active blocks with high probability

They should be separate from both product-space symmetrization and the
Rademacher/Sperner files.

## Boundary Rules

- No sign-flip invariance belongs here.
- No block partition construction belongs here.
- No project-specific `Fin` geometry belongs here beyond what is needed to state
  the indicator families.
- Downstream files should import these public counting theorems directly instead
  of reaching through some larger concentration helper bucket.
