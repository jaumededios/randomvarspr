# Imported/Rademacher/RandomSperner.lean - Blueprint

## Role

`Imported/Rademacher/RandomSperner` is the probabilistic lift of the
deterministic Sperner bound.

## Public Exports

- `sperner_sign_flip_bound`

## Explicit Dependencies

- `sperner_sign_flip_bound`
  - allowed project dependencies:
    `weighted_sign_interval_prob_le_inv_sqrt`,
    `avg_signed_eq_unsigned`,
    `chebyshev_active_count`

## Inputs

- deterministic interval-count bounds from `Sperner`
- fixed-sign distributional invariance from `SignInvariance`
- active-count tail bounds from `IndicatorTails`

## Why This Boundary Exists

This theorem is the exact place where the combinatorial Sperner estimate is
married to the probabilistic block argument. It is neither purely combinatorial
nor part of the generic indicator-tail layer, so it deserves its own module.

## Boundary Rules

- This file should not own the block partition or block variance estimates.
- This file should not own the final concentration theorem.
- It should export a clean probabilistic bound that `OneD/FiniteConcentration`
  can call as a black box.
